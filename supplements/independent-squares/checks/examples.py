"""Small optimum products, examples with prescribed menus and negative controls."""
from functools import lru_cache
from itertools import combinations

from cover import construct, domain_rows, faces, key, need, row, touches


def optimizer(family):
    """For any mask maximize first the number of positions, then the pairs."""
    members = sorted(family, key=key)
    adj = [sum(1 << j for j, v in enumerate(members) if touches(u, v)) for u in members]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return (0, 0), (), ()
        bit = mask & -mask
        i = bit.bit_length() - 1
        best = solve(mask ^ bit)
        (m, n), s, p = solve(mask & ~adj[i])
        if (m+1, n) > best[0]:
            best = (m+1, n), s + (members[i],), p
        rest = mask & adj[i] & ~bit
        while rest:
            other = rest & -rest
            rest -= other
            j = other.bit_length() - 1
            (m, n), s, p = solve(mask & ~(adj[i] | adj[j]))
            if (m+1, n+1) > best[0]:
                best = (m+1, n+1), s, p + ((members[i], members[j]),)
        return best
    return members, solve


def score(family):
    members, solve = optimizer(family)
    return solve((1 << len(members)) - 1)[0]


def square(k, a, b):
    return tuple(map(frozenset, (k, a, b)))


def need_three(rows):
    for f, g in combinations({h for t in rows for h in faces(t)}, 2):
        need(not all(f <= t or g <= t for t in rows), "unexpected two-face cover")
    for f, g, h in combinations({k for t in rows for k in faces(t)}, 3):
        if all(f <= t or g <= t or h <= t for t in rows):
            return
    raise ValueError("no three-face cover")


def connected(family):
    reached = {next(iter(family))}
    while True:
        grown = reached | {t for t in family if any(touches(t, u) for u in reached)}
        if grown == reached:
            return grown == family
        reached = grown


def blocks():
    from cover import sides
    R = frozenset
    i = square("pq", "ac", "bd")
    j = square("az", "bp", "ce")
    v = (R("qbdk"), R("qbkl"))
    first = domain_rows(i) | domain_rows(j) | set(v)
    first.update(map(R, ("abcp", "abdq", "bcdq", "acdq", "abcq",
                         "abpz", "acez", "acpq", "bdpq", "bdlq")))

    def g(s):
        return R(x if x in "ac" else x.upper() for x in s)

    domains = [i, j, tuple(map(g, i)), tuple(map(g, j))]
    pairs = [v, tuple(map(g, v)), (R("qacx"), R("Qacx"))]
    family = first | set(map(g, first)) | set(pairs[-1])
    return family, pairs, domains


def comparison():
    from cover import sides
    R = frozenset
    i, j = square("pq", "ac", "bd"), square("az", "bp", "ce")
    def g(s):
        return R(x if x in "ac" else x.upper() for x in s)
    family, pairs, domains = blocks()
    need(len(family) == 42 and connected(family), "unexpected family")
    need(score(family) == (11, 3), "comparison optimum")
    outside = {t for t in family if all(not touches(t, u) for pair in pairs for u in pair)}
    one_copy = domain_rows(i) | domain_rows(j) | set(map(R, ("abpz", "acez", "abcp")))
    need(outside == one_copy | set(map(g, one_copy)), "wrong pool for private squares")
    cover, budget, count = construct(family, set(), pairs, domains)
    need(budget == 33 and count["locals"] == 8 and count["doubles"] == 2,
         "unexpected comparison counts")
    for a, b, d, t in ((i, j, R("pabc"), R("qabc")),
                       (domains[2], domains[3], g("pabc"), g("qabc"))):
        here = {s.target for s in sides(a, 0) if s.target in family}
        need(d in here and t in here and len(here) == 5, "comparison sides")
        need_three(here)
        need(len({c for c in a[0] if any(c in u for u in here-{d})}) == 1,
             "other sides do not have one colour")
        need(sum(touches(d, w) for w in domain_rows(b)) == 2, "simple double")
        need(sum(touches(t, w) for w in domain_rows(b)) == 1, "wrong local")
        need(all(not touches(t, u) for pair in pairs[:2] for u in pair),
             "undesired paired contact")
        need(all(not touches(d, u) for pair in pairs for u in pair),
             "paired double")
        need(all(not core | {x} <= r for core, left, right in domains
                 for x in left | right for r in (d, t)), "initial contact")
    for end in pairs[-1]:
        need(sum(touches(t, end) for t in (R("qabc"), g("qabc"))) == 1,
             "both local contacts at an end")
    print("Comparison example", len(family), "rows, optimum (11, 3),",
          len(cover), "faces with budget", budget)


def priority():
    R = frozenset
    domains = [square("pq", "ac", "bd"), square("az", "bp", "ce"),
               square("br", "qa", "df")]
    pairs = [(R("bcde"), R("zcde")), (R("cpex"), R("bpex"))]
    family = set.union(*(domain_rows(d) for d in domains), *map(set, pairs))
    family.update(map(R, ("abcp", "abdq", "bcdq", "zcpe", "abpe")))
    need(score(family) == (8, 2), "priority optimum")
    cover, budget, count = construct(family, set(), pairs, domains)
    need(count["locals"] == 3 and count["doubles"] == count["exposed"] == 2,
         "priority target types")
    need(count["priority"] == 1 and R("bcd") in cover, "priority prescription")
    print("Priority example", len(family), "rows, optimum (8, 2),",
          len(cover), "faces with budget", budget)


def nearby():
    R = frozenset
    i, j = square("pq", "ac", "bd"), square("az", "bp", "ce")
    for t, ends in (("zcpe", ("bcde", "zcde")), ("zbce", ("bcdr", "bcer"))):
        pair = tuple(map(R, ends))
        family = domain_rows(i) | domain_rows(j) | set(pair) | set(map(R, ("pabc", "qbcd", t)))
        need(score(family) == (5, 1), "near optimum")
        _, _, count = construct(family, set(), [pair], [i, j])
        need(count["near"] == 1, "expected near assignment")
    print("Both cases of a double with two opposing locals")


def controls():
    R = frozenset
    i, j = square("pq", "ac", "bd"), square("pr", "ax", "by")
    given = set(map(R, ("pqbc", "pqda", "pray", "prbx")))
    need(all(not touches(u, v) for u, v in combinations(given, 2)), "control packing")
    for extra, wanted, domains, reason in (
            ({R("pabc")}, (2, 1), [i], "local without a paired contact"),
            ({R("xyzt")}, (3, 0), [i], "unblocked target"),
            (domain_rows(j), (4, 0), [i, j], "contact between groups")):
        family = domain_rows(i) | extra
        need(score(family) == wanted, "control optimum")
        try:
            construct(family, set(), [], domains)
        except ValueError as exc:
            need(str(exc) == reason, "unexpected rejection")
        else:
            raise ValueError("control accepted")
    print("Three controls rejected for the expected reasons")


if __name__ == "__main__":
    comparison()
    priority()
    nearby()
    controls()

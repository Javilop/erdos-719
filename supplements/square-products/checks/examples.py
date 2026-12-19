"""Small optimum products, examples with prescribed menus and negative controls."""
from functools import lru_cache
from itertools import combinations

from cover import construct, faces, key, menus, need, touches
from upgrades import row, move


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


def small():
    all_sets = {frozenset(u) for u in combinations(range(6), 4)}
    members, solve = optimizer(all_sets)
    tested = strict = 0
    for mask in range(1 << len(members)):
        family = {v for i, v in enumerate(members) if mask & (1 << i)}
        (m, _), singles, pairs = solve(mask)
        _, budget, _ = construct(family, set(singles), pairs)
        tested += 1
        strict += budget < 4 * m
    print("Subfamilies on six points", tested, "budget below four per row", strict)


def residual():
    t = row(0, 1, 2, 3)
    u, v = move(t, 0, 4), move(t, 1, 5)
    p = move(t, 2, 10)
    q = move(p, 0, 11)
    singles = {u, v}
    family = {u, v, t, p, q}
    for owner, d, y, z in [(u, row(1, 4), 0, 6), (u, row(1, 4), 5, 7),
                            (v, row(0, 5), 1, 8), (v, row(0, 5), 4, 9)]:
        w = d | row(y, z)
        singles.add(w)
        family.update((w, move(owner, 3, y), move(owner, 2, z)))
    family.update((row(1, 4, 0, 7), row(1, 4, 6, 5),
                   row(0, 5, 1, 9), row(0, 5, 8, 4), row(0, 1, 4, 5)))
    need(score(family) == (7, 1), "wrong optimal product")
    need(family == tetrahedra(family), "not induced by the shadow")
    purchases, budget, counts = construct(family, singles, [(p, q)])
    need((counts["double"], counts["residual"], counts["odd paths"]) == (6, 1, 4),
         "residual graph not recovered")
    need(budget == len(purchases) == 17, "residual accounting")
    print("Residual example", len(family), "tetrahedra, optimum product (7, 1),",
          len(purchases), "purchases")


def tetrahedra(family):
    shadow = {f for u in family for f in faces(u)}
    return {frozenset(q) for q in combinations(set.union(set(), *family), 4)
            if set(faces(frozenset(q))) <= shadow}


def blocks(t=5):
    singles, family = set(), set()
    for i, edge in enumerate(combinations(range(t), 2)):
        d = frozenset(edge)
        zs = list(range(t, t+3))
        ys = list(range(t+3+3*i, t+6+3*i))
        singles.update(d | row(z, y) for z, y in zip(zs, ys))
        for side in (zs, ys):
            family.update(d | row(j, k) for j, k in combinations(side, 2))
    family.update(singles)
    need(family == tetrahedra(family), "missing tetrahedra")
    purchases, budget, counts = construct(family, singles, [])
    need(len(singles) == counts["double"] == counts["odd paths"], "wrong block types")
    need(budget == len(purchases) == 2 * len(singles), "wrong block cover")
    print("Three-column blocks", len(family), "tetrahedra,", len(singles),
          "singles,", len(purchases), "purchases")


def shapes():
    u = row(0, 1, 2, 3)
    tests = {
        "star": [(row(0, 1), {2: 4, 3: 5}),
                 (row(0, 2), {1: 4, 3: 6}),
                 (row(0, 3), {1: 5, 2: 6})],
        "triangle": [(row(0, 1), {2: 4, 3: 5}),
                     (row(0, 2), {1: 4, 3: 6}),
                     (row(1, 2), {0: 4, 3: 7})],
        "path": [(row(0, 1), {2: 4, 3: 5}),
                 (row(0, 2), {1: 4, 3: 6})],
        "full": [(row(0, 1), {2: 4, 3: 5}),
                 (row(2, 3), {0: 4, 1: 5})],
        "rich": [(row(0, 1), {2: 4 + 2*i, 3: 5 + 2*i}) for i in range(3)],
    }
    for typ, data in tests.items():
        singles, family = {u}, {u}
        for d, tips in data:
            w = d | frozenset(tips.values())
            singles.add(w)
            family.add(w)
            family.update(move(u, c, tip) for c, tip in tips.items())
        need(score(family) == (len(singles), 0), "wrong optimum at " + typ)
        _, _, counts = construct(family, singles, [])
        need(counts[typ], "wrong type at " + typ)
        if typ == "path":
            t = row(1, 2, 3, 4)
            p, q = row(1, 2, 4, 7), row(2, 4, 7, 8)
            family.update((t, p, q))
            need(score(family) == (4, 1), "wrong exception product")
            _, _, counts = construct(family, singles, [(p, q)])
            need(counts["extra"] == 1, "missed path exception")
    print("Local types", ", ".join(sorted(tests)), "and one path exception")


def path_contacts():
    def block(base, x, w, y, tip, other):
        a, b = base
        u = base | row(x, w)
        singles = {u, row(a, x, y, tip), row(b, x, y, other)}
        members = singles | {base | row(w, y), move(u, b, y), move(u, a, y),
                             move(u, w, tip), move(u, w, other)}
        return singles, members
    # Two path rows share a single exceptional member.
    m1, a = block(row(1, 2), 0, 3, 4, 5, 6)
    m2, b = block(row(1, 2), 7, 4, 3, 8, 9)
    need(score(a | b) == (6, 0), "matched exceptions")
    _, _, stats = construct(a | b, m1 | m2, [])
    need(stats["extra"] == 1 and stats["path"] == 2, "exception not shared")
    # Three distinct labels at the same end. Change the extra point at the
    # first label as a control, then test the second optimum by the recurrence.
    p, q = row(0, 1, 2, 3), row(0, 1, 2, 4)
    for changed in (False, True):
        s, f = set(), {p, q}
        for i in range(3):
            w = 17 if changed and i == 0 else 5
            m, fam = block(row(0, 1, 2) - row(i), 6 + 3*i, w, 3, 7 + 3*i, 8 + 3*i)
            s.update(m)
            f.update(fam)
        if changed:
            need(score(f) > (10, 1), "dispersed labels did not improve the product")
        else:
            need(score(f) == (10, 1), "common point product")
            _, _, stats = construct(f, s, [(p, q)])
            need(stats["extra"] == 1 and stats["path"] == 3, "common point failed")
    print("Path exceptions: a matched pair, three requests, a dispersed control")


if __name__ == "__main__":
    small()
    residual()
    blocks()
    shapes()
    path_contacts()

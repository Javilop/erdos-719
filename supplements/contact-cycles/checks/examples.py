"""Examples, exact small optimizations and controls."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from circuits import (candidates, faces, need, paid, row, shadow, support, touch,
                      valid, word)
from cover import alternative, check_positions, key, shadow_cover, two_packings


def rows(s):
    return tuple(frozenset(map(int, t)) for t in s.split())


def score(family):
    """First maximize the packing size and then the number of paired positions."""
    members = sorted(family, key=key)
    adj = [sum(1 << j for j, v in enumerate(members) if touch(u, v)) for u in members]

    @lru_cache(None)
    def solve(mask):
        if not mask:
            return 0, 0
        bit = mask & -mask
        i = bit.bit_length() - 1
        m, p = solve(mask & ~adj[i])
        best = max(solve(mask ^ bit), (m+1, p))
        choices = mask & adj[i] & ~bit
        while choices:
            second = choices & -choices
            choices -= second
            j = second.bit_length() - 1
            m, p = solve(mask & ~(adj[i] | adj[j]))
            best = max(best, (m+1, p+1))
        return best
    return solve((1 << len(members)) - 1)


def induced(family):
    triples = shadow(family)
    return family == {row(*x) for x in combinations(support(family), 4)
                      if faces(row(*x)) <= triples}


def check_no_square(family, chosen, subset):
    owners = Counter(frozenset(u for u in chosen if touch(t, u)) for t in family-chosen)
    need(all(len(ns) >= 2 for ns in owners), "private or unblocked")
    need(all(freq <= 1 for ns, freq in owners.items() if len(ns) == 2 and ns & subset),
         "two alternatives for the same two owners")


def saturation():
    for k in range(2, 13):
        all_rows = {row(*x) for x in combinations(range(k+1), k)}
        cover, odd = shadow_cover(all_rows)
        need(len(cover) == (k+2)//2 and odd == int(k % 2 == 0), "odd correction")
    print("Saturated simplices in ranks 2 through 12")


def odd_example():
    a, b = row(0, 1, 2), row(3, 4, 5)
    targets = {row(*x, *y) for x, y in product(combinations(a, 2), combinations(b, 2))}
    domains = []
    for d in range(3):
        rim = [0, 3+(1+d) % 3, 2, 3+d, 1, 3+(2+d) % 3]
        c = tuple(row(6+d, *(rim[(i+s) % 6] for s in range(3))) for i in range(6))
        domains.append(c)
    family = targets | set().union(*domains)
    need(len(family) == 27 and induced(family), "odd example closure")
    need(score(family) == (9, 0), "odd example optimum")
    for mode in product(range(2), repeat=3):
        chosen = set().union(*(c[m::2] for c, m in zip(domains, mode)))
        check_no_square(family, chosen, chosen)
    extra, odd = shadow_cover(targets)
    need((len(extra), odd) == (5, 1), "odd example residual")
    kind, cover = alternative(family, domains)
    need(kind == "cover" and len(cover) == 23, "odd example cover")
    first = set().union(*(c[::2] for c in domains))
    second = set().union(*(c[1::2] for c in domains))
    _, bound = two_packings(family, first, second)
    need(bound == 23, "two-packing odd estimate")
    print("Odd example 27 tetrahedra, optimum (9, 0), 5 residual and 23 total faces")


def chain(t):
    first = rows("0123 1234 2345 0345 0456 0156 0167 0127")
    need(not frozenset.intersection(*first), "a common point")
    family = set(first)
    domains = [first]
    bridges = []
    # The first block uses 027,023 at its bridge. Map the next p,a to 3,7.
    apex, anchor, v, w = 3, 7, 0, 2
    for d in range(t):
        bridge = row(apex, anchor, v, w)
        bridges.append(bridge)
        x, y, z = range(8+3*d, 11+3*d)
        a = (anchor, x, y)
        b = (z, v, w)

        def cell(i, j):
            return row(*a, apex, b[j]) - {a[i]}

        grid = {cell(i, j) for i in range(3) for j in range(3)}
        order = ((0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1))
        domains.append(tuple(cell(i, j) for i, j in order))
        family.update(grid | {bridge})
        apex, anchor, v, w = z, w, apex, x
    need(len(family) == 10*t+8 and len(support(family)) == 3*t+8, "chain size")
    need(induced(family), "chain closure")
    initial = set().union(*(paid(c) for c in domains))
    need({u for u in family if faces(u).isdisjoint(initial)} == set(bridges),
         "wrong residual family")
    kind, cover = alternative(family, domains)
    need(kind == "cover" and len(cover) == 7*t+8, "chain cover")
    chosen = set().union(*(c[::2] for c in domains))
    check_no_square(family, chosen, set(first))
    if t <= 3:
        need(score(family) == (3*t+4, 0), "chain optimum")
    return len(family), len(cover)


def run_chains():
    for t in (1, 2, 3, 8):
        n, m = chain(t)
    print("Four chain lengths 1,2,3,8. Last size", n, "tetrahedra and", m, "faces")


def longer():
    # A ten-cycle and four complementary squares.
    c = rows("0123 1234 2345 3456 0356 0357 0578 0258 0289 0239")
    need(valid(c), "bad ten-cycle")
    f = row(2, 4, 5)
    targets = [(t, labels) for t, labels in candidates(c) if f in labels]
    need({word(t) for t, _ in targets} == {"0245", "1245", "2456", "2458"},
         "wrong candidates at 245")
    groups = [c]
    for i, (t, labels) in enumerate(targets):
        g, h = faces(t) - labels
        a, b = sorted(g & h)
        x, = g - h
        y, = h - g
        z, w = 10+2*i, 11+2*i
        square = (row(a, z, x, b), row(a, z, b, y), row(a, z, y, w), row(a, z, w, x))
        need(valid(square), "invalid square")
        groups.append(square)
    family = set().union(*groups) | {t for t, labels in targets}
    check_positions(family, groups)
    initial = set().union(*(paid(s) for s in groups))
    pending = {t for t in family if faces(t).isdisjoint(initial)}
    need(len(pending) == 4 and all(f <= t for t in pending), "bad fourfold face")
    need(score(family) == (13, 0), "longer-cycle optimum")
    first = set().union(*(c[::2] for c in groups))
    second = set().union(*(c[1::2] for c in groups))
    try:
        two_packings(family, first, second)
    except ValueError as exc:
        need(str(exc) == "multiplicity above two", "bad multiplicity rejection")
    else:
        raise ValueError("unrejected multiplicity")
    _, bound = two_packings(family, first, second, {f})
    need(bound == 27, "prepayment bound")
    print("Ten-cycle control with four pending members through 245, optimum (13, 0)")


def controls():
    c = rows("0123 1234 2345 0235")
    private = row(0, 1, 3, 5)
    fresh = row(6, 7, 8, 9)
    need(alternative(set(c) | {fresh}, [c])[0] == "packing", "missed augmentation")
    need(alternative(set(c) | {private}, [c])[0] == "product", "missed pair")
    ends = (row(0, 1, 5, 7), row(0, 1, 7, 8))
    # A purchase away from the contact leaves a side with a paired contact.
    bad = set(c) | set(ends) | {private}
    try:
        alternative(bad, [c], pairs=[ends])
    except ValueError as exc:
        need(str(exc) == "pending paired contact below two", "bad paired control")
    else:
        raise ValueError("unrejected paired control")
    presc = {row(0, 1, 7), row(0, 1, 5), row(5, 7, 8)}
    need(alternative(bad, [c], pairs=[ends], pair_faces=presc)[0] == "cover",
         "missed paired prescription")
    print("Controls for augmentation, product improvement and paired contacts")


if __name__ == "__main__":
    saturation()
    odd_example()
    run_chains()
    longer()
    controls()

"""Finite checks for the contact graph and two sharp failure modes."""

from fractions import Fraction as Q
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def adjacent(a, b):
    return len(a & b) == len(a) - 1


def common_neighbours(k, extra):
    f = frozenset(range(k))
    g = (f - {k-1}) | {k}
    common = f & g
    counts = [0, 0]
    for v in combinations(range(k+1+extra), k):
        a = frozenset(v)
        if not (adjacent(a, f) and adjacent(a, g)):
            continue
        tests = (common <= a, a <= f | g)
        check(sum(tests) == 1, "common neighbour classification")
        counts[tests.index(True)] += 1
    check(counts == [extra, k-1], "common neighbour count")
    return sum(counts)


def disjoint_owners(k, through_face):
    # All three contact rows are neighbours, each touching a separate pair of owners.
    f = frozenset(range(k))
    g = (f - {k-1}) | {k}
    q = (f - {k-1}) | {k+1} if through_face else (f - {k-2}) | {k}
    rows = (f, g, q)
    check(all(adjacent(x, y) for x, y in combinations(rows, 2)), "triangle")
    owners = [(row - {i}) | {k+2+2*j+i} for j, row in enumerate(rows)
              for i in range(2)]
    check(not any(adjacent(x, y) for x, y in combinations(owners, 2)),
          "owners avoid one another")
    incidences = [{i for i, owner in enumerate(owners) if adjacent(row, owner)}
                  for row in rows]
    check([len(v) for v in incidences] == [2, 2, 2], "two owners per row")
    check(len(set.union(*incidences)) == 6, "disjoint owner sets")
    # Integrate the independent coins for the three chosen rows. This
    # local check only uses the event that the owners have all been sampled.
    s = Q(1, 2**35)
    biases = [Q(1, 2)] * 3
    total = Q(0)
    for mask in range(64):
        sample = {i for i in range(6) if (mask >> i) & 1}
        if all(v <= sample for v in incidences):
            total += s**len(sample)*(1-s)**(6-len(sample))*biases[0]**3
    check(total == (s*s/2)**3, "triangle selection probability")


def shared_owners(k):
    f = frozenset(range(k))
    tested = 0
    for b in range(2, k+1):
        owners = [(f - {j}) | {k+j} for j in range(b)]
        two = 0
        exterior = set()
        for i, x in product(f, range(k, k+b+1)):
            g = (f - {i}) | {x}
            if g in owners:
                continue
            shared = {j for j, owner in enumerate(owners) if adjacent(g, owner)}
            check(shared == {j for j in range(b) if j == i or x == k+j},
                  "incidence rule")
            if len(shared) == 2:
                two += 1
            if len(shared) == 1 and not any((g & f) <= u for u in owners):
                key = (i, min(shared))
                check(key not in exterior, "unique extension")
                exterior.add(key)
            tested += 1
        check(two == b*(b-1), "double overlap count")
        check(len(exterior) == b*(k-b), "external overlap count")
    return tested


def sampling():
    trials = 0
    h = Q(1, 2**32)
    s = h / 3
    for t in range(2, 13):
        A = 2**(3*t)
        low = t//2 + 1
        H = h*(h/s)**(t-1)
        x = 2*A*H
        for b in range(low, t+1):
            bias = A*h**b*s**(1-b)/x
            check(0 < bias < 1, "coin probability")
            for shared in (0, 1, 2):
                direct = bias*s**(b-shared)
                check(direct == (A/x)*s**(1-shared)*h**b,
                      "conditional retention")
                if shared > 0:
                    check(direct > bias*s**b, "lost overlap correction")
                trials += 1
    return trials


def controls():
    # For t=2, A=64 and R=32 a clique on 33 vertices meets the
    # degree bound but has independence number 1, below 2*33/A.
    n = 33
    clique_edges = set(combinations(range(n), 2))
    check(all(sum(v in e for e in clique_edges) == 32 for v in range(n)),
          "clique degree")
    check(all(pair in clique_edges for pair in combinations(range(n), 2)),
          "clique independence number")
    check(2*n > 64, "triangle exclusion is needed")

    # Replacing 2^(3t) by 2^t would assert independence number at
    # least 5/2 on a triangle-free five-cycle with maximum degree 2.
    edges = [frozenset((i, (i+1) % 5)) for i in range(5)]
    triples = [frozenset(x) for x in combinations(range(5), 3)]
    check(all(sum(i in e for e in edges) == 2 for i in range(5)), "cycle degree")
    check(all(0 < sum(e <= t for e in edges) < 3 for t in triples),
          "no triangle and no independent triple")
    check(2*5 > 4*2, "smaller exponent must fail")


if __name__ == "__main__":
    pairs = sum(shared_owners(k) for k in range(4, 13))
    third = sum(common_neighbours(k, e)
                for k, e in product(range(4, 13), range(1, 6)))
    triangles = 0
    for k, b in product(range(4, 13), (True, False)):
        disjoint_owners(k, b)
        triangles += 1
    print("Neighbour configurations", pairs)
    print("Common neighbours checked", third)
    print("Triangles with disjoint owner sets", triangles)
    print("Conditional probabilities checked", sampling())
    controls()
    print("Clique and odd-cycle controls passed")

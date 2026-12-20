"""Check the blocks, shadows and packing states in the separation example."""
from collections import Counter
from itertools import combinations

BLOCK = ("23", "56", "24", "45", "25", "36")
PAIRS = ((0, 1), (0, 3), (1, 2), (2, 5), (3, 5), (4, 5))
REPLACEMENTS = (
    ((2,), (3,)),
    ((5,), (1,)),
    ((5,), (0,)),
    ((3, 4), (1,)),
    ((2, 4), (0,)),
    ((2, 3), ()),
)


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def block():
    edges = [frozenset(s) for s in BLOCK]
    check(not any(all(not (x & y) for x, y in combinations(t, 2))
                  for t in combinations(edges, 3)), "three disjoint edges")
    available = tuple((i, j) for i, j in combinations(range(6), 2)
                      if not edges[i] & edges[j])
    check(available == PAIRS, "matching table")
    for (i, j), expected in zip(PAIRS, REPLACEMENTS):
        got = tuple(tuple(a for a, b in enumerate(edges)
                          if a != old and not b & edges[other])
                    for old, other in [(i, j), (j, i)])
        check(got == expected, "private lists")
    initial = frozenset([PAIRS[0]])
    current = initial
    for target in (3, 5, 6):
        current = frozenset(p for p in PAIRS
                            if any(set(p) & set(q) for q in current))
        check(current == frozenset(PAIRS[:target]), "reachable blocks")
    print("Block states 6, reached after zero to three steps 1 3 5 6")


def full_family(k):
    H = frozenset(range(k-1))
    digits = {"2": k, "5": k+1}
    def edge(i, name):
        local = {x: k+2+3*i+j for j, x in enumerate(("3", "4", "6"))}
        return frozenset({**digits, **local}[x] for x in name)
    F = [H - {i} | edge(i, name) for i in sorted(H) for name in BLOCK]
    n = len(F)
    check(n == len(set(F)), "repeated row")
    check(not frozenset.intersection(*F), "universal point")
    faces = Counter(r - {v} for r in F for v in r)
    check(all(len(x)==k-1 for x in faces), "rank")
    cross = 0
    for i, j in combinations(range(n), 2):
        hit = len(F[i] & F[j]) >= k-1
        if i//6 != j//6:
            check(hit == (i%6 == j%6 == 4), "cross-block contacts")
            cross += int(hit)
        else:
            check(hit == bool(set(BLOCK[i%6]) & set(BLOCK[j%6])), "block graph")
    # Reconstruct the entire clique family by unions of two shadow faces.
    # Every k-clique is the union of any two of its distinct faces.
    candidates = {x | y for x, y in combinations(faces, 2) if len(x | y) == k}
    found = {r for r in candidates if all(r - {v} in faces for v in r)}
    check(found == set(F), "incomplete shadow")
    cycle = Counter(r - {v} for j, r in enumerate(F) if j%6 != 4 for v in r)
    check(max(cycle.values()) == 2, "cycle capacity")
    cover = {H - {i} | {v} for i in H for v in edge(i, "235")}
    check(len(cover) == 3*(k-1) and all(any(x < r for x in cover) for r in F),
          "cover")
    print("Separation rank", k, "rows", n, "shadow", len(faces),
          "cross contacts", cross, "packing", 2*(k-1), "cover", len(cover))


if __name__ == "__main__":
    block()
    for rank in range(4, 11):
        full_family(rank)

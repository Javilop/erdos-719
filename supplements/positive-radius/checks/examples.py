"""Two clique-family examples. Standard Python, no search library."""
from itertools import combinations, permutations, product, count
from collections import defaultdict


def check(value, meaning):
    if not value:
        raise ValueError(meaning)


def subsets(row, k):
    return map(frozenset, combinations(sorted(row), k))


def shadow(family):
    return {f for x in family for f in subsets(x, 3)}


def closure(triples):
    # The first two faces of every tetrahedron share two points.
    stars = defaultdict(set)
    for h in triples:
        for a in subsets(h, 2):
            stars[a].add(h)
    candidates = {x | y for s in stars.values() for x, y in combinations(s, 2)}
    return {x for x in candidates if all(f in triples for f in subsets(x, 3))}


def touches(x, y):
    return len(x & y) >= 3


def packing(rows):
    return all(not touches(x, y) for x, y in combinations(rows, 2))


def sharp():
    r, d, w = frozenset((0, 1)), frozenset((2, 3, 4)), frozenset(range(2, 7))
    family = {r | p for p in subsets(w, 2)} | {d | {v} for v in r}
    h = shadow(family)
    check(len(h) == 26 and closure(h) == family, "sharp closure")
    check(closure(h - {d}) != family, "missing face control")
    check(closure(h) != family - {d | {0}}, "missing row control")
    maxes = [m for m in combinations(family, 3) if packing(m)]
    check(len(maxes) == 12, "sharp packings")
    check(not any(packing(m) for m in combinations(family, 4)), "sharp maximum")
    for m in maxes:
        for u in m:
            other = set(m) - {u}
            choices = [x for x in family - set(m) if packing([x, *other])]
            check(len(choices) == 1 and touches(choices[0], u), "sharp privacy")
    pays = {t: {x for x in family if t <= x} for t in h}
    check(not any(set.union(*cs) == family for cs in combinations(pays.values(), 4)),
          "sharp lower bound")
    payments = [d] + [r | {x} for x in range(2, 6)]
    check(set.union(*(pays[t] for t in payments)) == family, "sharp upper bound")
    print("Induced equality: 26 faces, 12 rows, 12 maximum packings, nu=3, tau=5")


def comparison(t):
    a = frozenset(range(4))
    bases = [a - {i} for i in range(4)]
    r = frozenset((1, 2))
    names = count(4)

    def fresh(k):
        return tuple(next(names) for _ in range(k))

    b = (3, *fresh(t-1))
    tips = [fresh(t+1), fresh(2), fresh(2), fresh(2)]
    grid = {r | {u, x} for u in b for x in tips[0]}
    binary = [[bases[i] | {x} for x in tips[i]] for i in range(1, 4)]
    joins = set()
    guards = {}
    for i, j in [*combinations(range(4), 2), (1, 1)]:
        common = bases[i] & bases[j]
        pairs = product(tips[i], tips[j]) if i != j else [tips[i]]
        for x, y in pairs:
            for p in subsets(common, 2):
                joins.add(p | {x, y})
            for v in common:
                f = frozenset((v, x, y))
                guards[f] = tuple(f | {z} for z in fresh(2))

    main = grid.union(*binary)
    ordinary = main | {a} | joins
    family = ordinary.union(*guards.values())
    h = shadow(family)
    check(closure(h) == family, "comparison closure")
    check(len(guards) == 12*t + 39 and len(joins) == 6*t + 21, "counts")
    check(all(sum(f <= y for f in guards) == 2 for y in joins), "two guards")
    check(all(not any(f <= y for f in guards) for y in main | {a}), "no other guards")
    # The two choices of each guard have identical contacts with all other rows.
    for f, (x, y) in guards.items():
        check(touches(x, y), "guard pair")
        for z in family - {x, y}:
            check(touches(x, z) == touches(y, z) == (f <= z), "guard symmetry")
    check(all(sum(touches(y, z) for z in group) == 2
              for group in binary for y in [a]), "central contacts")
    # Check every maximum packing up to the independent guard transpositions.
    # A connector costs two disjoint guard positions, as proved in the paper.
    checked = 0
    for s in permutations(tips[0]):
        g = tuple(r | {u, v} for u, v in zip(b, s))
        for w in product(*binary):
            m = g + w
            check(packing(m), "main packing")
            alt = [r | {u, s[-1]} for u in b] + [
                next(iter(set(group) - {x})) for group, x in zip(binary, w)]
            priv = [{x} for x in alt]
            seen = [set() for _ in m]
            for z in main | {a}:
                if z in m:
                    continue
                owners = [j for j, u in enumerate(m) if touches(u, z)]
                check(owners, "maximality")
                if len(owners) == 1:
                    seen[owners[0]].add(z)
            check(seen == priv, "comparison privacy")
            check(all(touches(x, y) for x, y in combinations(alt[:t], 2)),
                  "incompatible grid alternatives")
            for i, j in combinations(range(t), 2):
                z = r | {b[i], s[j]}
                check(z in grid and [q for q, x in enumerate(m) if touches(z, x)] == [i, j],
                      "two grid contacts")
            primary = (g[0], *w)
            replacement = (alt[0], *alt[t:])
            for i, j in combinations(range(4), 2):
                z = (bases[i] & bases[j]) | (primary[i] - bases[i]) | (primary[j] - bases[j])
                check(z in joins and all(touches(z, primary[q]) and
                      not touches(z, replacement[q]) for q in (i, j)), "six constraints")
                check(primary[i] - z == {j} and primary[j] - z == {i}, "directions")
            check(all((bases[1] - {v}) | set(tips[1]) in joins for v in bases[1]),
                  "three internal members")
            checked += 1
    choices = list(product(*bases))
    check(len(choices) == 81 and not any(
        all(c[i] == j or c[j] == i for i, j in combinations(range(4), 2))
        for c in choices), "no full selection")
    check(any(all(c[i] == j or c[j] == i for i, j in [(0, 1), (1, 2), (2, 3), (0, 3)])
              for c in choices), "cycle control")
    print(f"Comparison t={t}: {len(h)} faces, {len(family)} rows, {len(guards)} guards,"
          f" {checked} main packings, 81 direction choices")


if __name__ == "__main__":
    sharp()
    comparison(4)

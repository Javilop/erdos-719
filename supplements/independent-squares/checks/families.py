"""Finite tests of the constructive alternative."""
from collections import Counter
from itertools import combinations

from alternative import alternative
from cover import domain_rows, faces, key, need, row, sides
from geometry import I, J


def supersets(base, options):
    values = sorted(options, key=key)
    for n in range(1 << len(values)):
        yield base | {t for i, t in enumerate(values) if n & (1 << i)}


def six():
    base = domain_rows(I)
    more = {frozenset(t) for t in combinations("pqabcd", 4)} - base
    counts = Counter(alternative(f, set(), [], [I])[0] for f in supersets(base, more))
    need(counts == {"packing": 1024, "product": 1020, "cover": 4}, "six points")
    print("All 2048 families containing one square on six points",
          *(counts[x] for x in ("packing", "product", "cover")))


def mixed():
    base = domain_rows(I) | domain_rows(J)
    shadow = {f for u in base for f in faces(u)}
    double = frozenset("pabc")
    local = set()
    support = set()
    for i, d in enumerate((I, J)):
        for t in sides(d, i):
            if t.target != double:
                available = sorted(set(faces(t.target)) - shadow, key=key)
                need(available, "unavailable supporting face")
                support.add(available[0])
                local.add(t.target)
    pairs = []
    for i, h in enumerate(sorted(support, key=key)):
        x, y = str(i)+"x", str(i)+"y"
        p, q = h | {x}, (h - {min(h)}) | row(x, y)
        pairs.append((p, q))
        base.update((p, q))
    base.add(double)
    counts = Counter(alternative(f, set(), pairs, [I, J])[0]
                     for f in supersets(base, local))
    need(counts == {"packing": 15600, "cover": 784}, "two squares")
    print("Two squares and a double with", len(pairs), "pairs, varying", len(local),
          "locals", *(counts[x] for x in ("packing", "product", "cover")))


def improvement():
    from exposed import P, Q, description
    from examples import score

    i, j, t, d = description(0, 1, 2, 4, 5, 6, 7, 8)
    k, h, u, e = description(0, 1, 3, 9, 10, 11, 12, 13)
    groups = [i, j, k, h]
    f = set.union(*(domain_rows(x) for x in groups), {t, d, u, e, P, Q})
    need(score(f) == (9, 2), "wrong improved optimum")
    kind, result = alternative(f, set(), [(P, Q)], groups)
    need(kind == "product" and len(result[1]) == 2, "missed two-label improvement")
    print("Two exposed labels give an improved product (9, 2)")


if __name__ == "__main__":
    six()
    mixed()
    improvement()

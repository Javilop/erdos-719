"""Constructions for the multiplicity balance. All point sets use Python integers."""
from collections import Counter
from itertools import combinations as choose, product
from local import need

F = frozenset


def subsets(t, r=3):
    return map(F, choose(t, r))


def touch(a, b):
    return len(a & b) > 2


def degree(family):
    return Counter(f for t in family for f in subsets(t))


def closed(family):
    points, faces = set().union(*family), degree(family)
    for f in faces:
        for i in points - f:
            s = f | {i}
            need(s in family or not all(g in faces for g in subsets(s)))


def sparse_tops(family):
    tops = Counter(a | b for a, b in choose(family, 2) if touch(a, b))
    return max(tops.values(), default=0) <= 3


def suppress(family):
    def select(g, rows, active):
        lists = [[row - {a} for a in sorted(g) if active[row - {a}] == 4]
                 for row in rows]
        for candidate in product(*lists):
            if all(a | b not in current for a, b in choose(candidate, 2)):
                return candidate
        need(sum(3 - len(l) for l in lists) > 2)
        return []

    n, p = len(family), len(degree(family))
    current = set(family)
    bought = set()
    while True:
        active = degree(current)
        for g in sorted(active, key=sorted):
            rows = sorted((t for t in current if g <= t), key=sorted)
            chosen = select(g, rows, active)
            if chosen:
                for f in chosen:
                    need(sum(f <= t for t in current) == 4)
                    current = {t for t in current if not f <= t}
                    bought.add(f)
                need(g not in bought and all(not g <= t for t in current))
                break
        else:
            break
    h = len(bought)
    s = p - len(active) - h
    need(h <= 4 * s and len(current) == n - 4 * h)
    high = {f for f in active if active[f] == 4}
    d = len(active) - len(high)
    types = Counter(sum(f not in high for f in subsets(t)) for t in current)
    need(2*d <= 3*types[3] + 8*types[4])
    need(28*len(high) <= 20*(types[1] + 2*types[2]) + 28*types[3])
    need(7*len(active) <= 68*(len(active) - len(current)))
    need(68*n - 61*p <= 783*s)
    print("suppression purchases, additional disappearances:", h, s)


def regular():
    a, b = list(range(4)), list(range(4, 8))
    pts = list(range(8, 14))
    graph = {e for e in subsets(pts, 2) if len({v // 2 for v in e}) == 2}
    family = {e | {u, v} for e in graph for u in a for v in b}
    matchings = [F(m) for m in choose(graph, 3) if len(set().union(*m)) == 6]
    partition = next(q for q in choose(matchings, 4) if set().union(*q) == graph)
    packed = {e | {u, v} for u in a for v in b for e in partition[(u + v) % 4]}
    cover = {e | {u} for e in graph for u in a}
    need(sparse_tops(family) and packed <= family)
    closed(family)
    degrees = degree(family)
    need(set(degrees.values()) == {4})
    need(set(degree(packed).values()) == {1})
    need(all(any(c <= t for c in cover) for t in family))
    need(len(packed) == len(cover) == 48)
    print("regular family, active faces, packing and cover:",
          len(family), len(degrees), len(packed), len(cover))
    suppress(family)


def chain(r, t):
    # The first and last attachments of successive triangles have one
    # exterior point in common. All remaining new names are distinct.
    common = F([0, 1])
    fresh = iter(range(3 * r + 2, 3 * r + 2 + 9 * r * t))
    family, packed, anchors = set(), set(), set()
    blocks = []
    previous = None
    for i in range(r):
        part = list(range(3 * i + 2, 3 * i + 5))
        core = {common | e for e in subsets(part, 2)}
        family |= core
        blocks.append(core)
        packed.add(next(iter(core)))
        for j, v in enumerate(part):
            for k in range(t):
                x = previous if i and not j and not k else next(fresh)
                family.add(common | {v, x})
                anchors.update(F([d, v, x, next(fresh)]) for d in common)
                previous = x
    family |= anchors
    packed |= anchors
    closed(family)
    need(sparse_tops(family))
    degree_counts = degree(family)
    rest = family - anchors - set().union(*blocks)
    need(all(sum(touch(a, r) for r in family - {a}) == 1 for a in anchors))
    need(all(sum(touch(t, a) for a in anchors) == 2 for t in rest))
    need(set(degree(packed).values()) == {1})
    need(all(sum(touch(a, b) for b in family - {a} - rest) == 2
             for core in blocks for a in core))
    need(all(all(degree_counts[a & b] == t + 2 for a, b in choose(core, 2))
             for core in blocks))
    found = {next(iter(family))}
    while True:
        grown = {a for a in family if any(touch(a, b) for b in found)}
        if grown == found:
            break
        found = grown
    need(found == family)
    q = sum(4 - degree_counts[f] for a in packed for f in subsets(a))
    n, p = len(family), len(degree_counts)
    need(n == 3*r + 9*r*t and p == 9*r + 27*r*t - (r-1))
    need(len(packed) == r + 6*r*t)
    need(q == r * (10 - 2*t) + 66*r*t and p - n <= q)
    print("chain r,t and rows, faces, maximum, q:", r, t, n, p, len(packed), q)


def extras():
    for k in (3, 4):
        target = F(range(4))
        m = {target - {i} | {i + 4} for i in range(k)}
        need(all(not touch(u, v) for u, v in choose(m, 2)))
        need(sum(touch(target, u) for u in m) == k)
        need(sparse_tops(m | {target}))
    print("three and four owners checked")

    complete = set(subsets(range(5), 4))
    need(not sparse_tops(complete))
    need(all(touch(x, y) for x, y in choose(complete, 2)))
    d = degree(complete)
    need(len(d) == 10 and set(d.values()) == {2})
    need(all(not all(any(f <= t for f in cover) for t in complete)
             for cover in choose(d, 2)))
    need(any(all(any(f <= t for f in cover) for t in complete)
             for cover in choose(d, 3)))
    need(6 * 3 > 18 + len(d) - len(complete) - 8)
    print("complete five-point support rejects removal of the support term")

    for k in (4, 9):
        base = F([0, 1, 2])
        book = {base | {j + 3} for j in range(k)}
        n, p, excess = len(book), len(degree(book)), max(0, k - 4)
        need(n + p > 15 and 4 - (k - 1) + excess == 1)
        need(all(base <= t for t in book))
        if k == 4:
            need(p - n == 16 - (k + 3))
        else:
            need(4 - (k - 1) < 1)
    print("four-row book and long-book correction checked")


if __name__ == "__main__":
    regular()
    chain(2, 2)
    chain(3, 7)
    extras()

"""Direct matching and packing tests on scaled-down instances."""
from itertools import combinations, product
from math import comb, prod

from instance import System, check


def maximal_then_augment(g):
    singles = set(g)
    pairs = []
    for x in sorted(g):
        if x not in singles:
            continue
        choices = singles & g[x]
        if choices:
            y = min(choices)
            singles -= {x, y}
            pairs.append((x, y))
    while len(singles) >= 2:
        x, y = sorted(singles)[:2]
        singles -= {x, y}
        i, u, v = next((i, u, v)
                       for i, p in enumerate(pairs)
                       for u, v in (p, p[::-1]) if u in g[x] and v in g[y])
        pairs[i] = (x, u)
        pairs.append((y, v))
    return pairs


def matchings(k, b):
    points = list(product(range(k-1), range(b)))
    graph = {x: {y for y in points if y[0] != x[0]} for x in points}
    out = []
    for _ in range(b):
        check(min(map(len, graph.values())) * 2 >= len(points))
        pairs = maximal_then_augment(graph)
        check(len({x for p in pairs for x in p}) == 2*len(pairs))
        check(len(pairs) == len(points)//2)
        for x, y in pairs:
            graph[x].remove(y)
            graph[y].remove(x)
        out.append(pairs)
    return out


def packing(r, b, k=7):
    """The smaller k in this test affects neither the incidence rule
    nor the packing construction. The quantitative rigidity estimates
    are only claimed in the article's range.
    """
    s = System(r, b, k)
    match = matchings(k, b)
    used = set()
    rows = 0
    for indices in product(product((1, -1), range(b)), repeat=s.m):
        sign = prod(q[0] for q in indices)
        union = tuple(('u', j, v, copy) for j, (v, copy) in enumerate(indices))
        for i in range(k):
            others = [j for j in range(k) if j != i]

            def position(x):
                j, copy = x
                if sign == 1:
                    return ('x', i, others[j], copy)
                return ('x', others[j], i, copy)
            for copy in range(b):
                a = ('a', i, copy)
                h = (sum(x[1] for x in indices) + copy) % b
                for x, y in match[h]:
                    row = union + (a, position(x), position(y))
                    check(len(set(row)) == r+1)
                    roles = []
                    for boundary in combinations(row, r):
                        f = frozenset(boundary)
                        check(f not in used)
                        used.add(f)
                        roles.append(s.label(tuple(q[:-1] for q in boundary)))
                    check(roles.count('source') == 2 and roles.count('fixed') == r-1)
                    rows += 1
    check(rows == (2*b)**s.m * s.h * (s.t//2))
    check(len(used) == (r+1)*rows)
    print('r', r, 'b', b, 'groups', k, 'lifted rows', rows, 'distinct faces', len(used))
    s.sorted_label.cache_clear()


def bose():
    for h in range(1, 26, 2):
        pairs = set()
        half = (h + 1)//2
        triples = [tuple((i, c) for c in range(3)) for i in range(h)]
        for i, j in combinations(range(h), 2):
            for c in range(3):
                triples.append(((i, c), (j, c), (((i+j)*half) % h, (c+1) % 3)))
        for tri in triples:
            for a, b in combinations(tri, 2):
                check(a != b and frozenset((a, b)) not in pairs)
                pairs.add(frozenset((a, b)))
        check(len(pairs) == comb(3*h, 2))
    print('Bose construction on orders 3, 9, ..., 75.')


if __name__ == '__main__':
    packing(3, 1)
    packing(3, 3)
    packing(4, 2)
    packing(5, 2)
    packing(6, 2)
    bose()

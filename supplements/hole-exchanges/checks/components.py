"""Independent components, prescribed matchings and the examples in Sections 9A-9D."""
from collections import Counter
from itertools import combinations
from functools import lru_cache

from links import (all_graphs, all_matchings, bits, graph, require, scores,
                   subsets, union_neighbors)


def edge_masks(g, v):
    return [x | z for x, z in combinations(bits(v), 2) if g[x] & z]


def component_tests():
    graphs = payments = components = choices = 0
    for g in all_graphs(5):
        v = sum(g)
        p = union_neighbors(g, v)
        if any(s and not s & union_neighbors(g, s) and
               union_neighbors(g, s).bit_count() <= s.bit_count() for s in subsets(p)):
            continue
        graphs += 1
        score = scores(g)
        net = {d: score(d) - d.bit_count() for d in subsets(v)}

        @lru_cache(maxsize=None)
        def weight(t):
            nonlocal components, choices
            components += 1
            es = edge_masks(g, t)
            best = 0  # Omit this component.
            for d in subsets(t):
                k = union_neighbors(g, d) & t
                if k & d:
                    continue
                into = [n for n in all_matchings(g, k | d)
                        if len(n) == k.bit_count() and all(e & d and e & k for e in n)]
                if not into:
                    continue
                for m in all_matchings(g, t & ~(k | d)):
                    choices += 1
                    worst = max(min(u.bit_count() for u in subsets(t)
                                    if all(e in m or e in n or e & u for e in es))
                                for n in into)
                    best = max(best, d.bit_count() + len(m) - worst)
            return best

        for y in subsets(v):
            payments += 1
            left = p & ~y
            gain = -y.bit_count()
            while left:
                t = left & -left
                while union_neighbors(g, t) & (left - t):
                    t |= union_neighbors(g, t) & left
                left -= t
                gain += weight(t)
            require(gain <= max(net[y | extra] for extra in subsets(v - y)))
    print("Graphs, payments, distinct components and prescriptions:",
          graphs, payments, components, choices)


def matching_examples():
    tree = [(i, i + 1) for i in range(9) if i != 4] + [(2, 7)]
    tree_g = graph(10, tree)
    all_tree = list(all_matchings(tree_g, (1 << 10) - 1))
    first = max(map(len, all_tree))
    joined = max(len(a) + len(b) for a in all_tree for b in all_tree
                 if set(a).isdisjoint(b))
    residual = [max(len(b) for b in all_tree if set(a).isdisjoint(b))
                for a in all_tree if len(a) == first]
    require(first == 5 and joined == 8 and residual == [2])
    print("Tree matching number, largest disjoint union and residual:",
          first, joined, residual[0])
    # At t=1 compare all 65,536 deletion sets to the claimed optimum.
    g = graph(16, tree + [(i, j) for i in range(10) for j in range(10, 16)])
    v = sum(g)
    q = v & ~1023
    score = scores(g)
    require(max(score(y) - y.bit_count() for y in subsets(v) if y) == -1)
    require(score(0) == 0)
    require(max(score(q | d) - (q | d).bit_count() for d in subsets(1023)) == -1)
    # The old weights pass all payments with holes, computed on the forest.
    path_edges = edge_masks(tree_g, 1023)
    path_pairs = {tuple(sorted(a + b)) for a in all_tree for b in all_tree
                  if set(a).isdisjoint(b)}
    for d in subsets(1023):
        kept = set(e for e in path_edges if not e & d)
        b2 = max(len(pair) for pair in path_pairs if kept.issuperset(pair))
        require(3 + 10 - d.bit_count() - b2 + 1 <= 6 + d.bit_count())
    print("One copy, all 65536 deletion sets and 1024 residual forests checked.")
    for t in (1, 2, 7):
        start = 10 * t
        q = set(range(start, 16 * t))
        edges = [(i + a, i + b) for i in range(0, start, 10) for a, b in tree]
        edges += [(i, j) for i in range(start) for j in q]
        for kind in (0, 1):
            paid = set(q)
            chosen = set()
            for i in range(0, start, 10):
                if kind == 0:
                    paid.update([i+2, i+7])
                    chosen.update((i+a, i+b) for a, b in
                                  ((0, 1), (2, 7), (3, 4), (5, 6), (8, 9)))
                else:
                    paid.update([i+1, i+3, i+7])
                    chosen.update((i+a, start + (i // 10) * 6 + j)
                                  for j, a in enumerate((0, 1, 2, 3, 4, 7)))
                    chosen.update([(i+5, i+6), (i+8, i+9)])
            ends = set(x for e in chosen for x in e)
            require(chosen <= set(edges) and len(ends) == 2 * len(chosen))
            require(all(e in chosen or paid.intersection(e) or not ends.intersection(e)
                        for e in edges))
            require(q <= paid and len(chosen) + 4*t - 1 - len(paid)
                    == (t - 1 if kind == 0 else 3*t - 1))
    print("Both exchanges verified for t = 1, 2, 7.")


def negative():
    # The lower residual matching number cannot always replace the upper one.
    edges = [(i, i+1) for i in range(4)] + [(x, y) for x in (0, 4) for y in (5, 6)]
    costs = Counter()
    for s in (1, 2, 3):
        for m in combinations(edges, s):
            ends = {x for e in m for x in e}
            if len(ends) != 2*s:
                continue
            needed = [e for e in edges if e not in m and ends.intersection(e)]
            forced = ends.intersection({5, 6})
            cost = min(len(u) for n in range(8) for u in combinations(range(7), n)
                       if forced.issubset(u) and all(set(u).intersection(e) for e in needed))
            costs[(s, cost)] += 1
    require(costs == {(1, 2): 8, (2, 3): 7, (2, 4): 10, (3, 4): 8})
    path = graph(5, edges[:4])
    matchings = list(all_matchings(path, 31))
    values = {max(len(n) for n in matchings if set(n).isdisjoint(m))
              for m in matchings if len(m) == 2}
    require(values == {1, 2} and 5 - 2 - min(values) == 2)
    full = graph(15, edges + list(combinations(range(7, 15), 2))
                 + [(x, y) for x in (5, 6) for y in range(7, 15)])
    evaluate = scores(full)
    require(max(evaluate(y) - y.bit_count() for y in subsets(sum(full)) if y) == -1)
    print("Seven-vertex costs by matching size and payment:", sorted(costs.items()))
    print("Invalid path weight rejected on all 32767 nonempty deletion sets.")


if __name__ == "__main__":
    component_tests()
    matching_examples()
    negative()

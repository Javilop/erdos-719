"""Finite graph tests for the star exchange. Uses only Python's standard library."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


def require(condition):
    if not condition:
        raise ArithmeticError("graph check failed")


def bits(x):
    while x:
        b = x & -x
        yield b
        x -= b


def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y - 1) & x


def graph(n, edges):
    g = {1 << i: 0 for i in range(n)}
    for i, j in edges:
        x, y = 1 << i, 1 << j
        g[x] |= y
        g[y] |= x
    return g


def all_graphs(n):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        yield graph(n, [e for i, e in enumerate(edges) if (mask >> i) & 1])


def union_neighbors(g, w):
    result = 0
    for v in bits(w):
        result |= g[v]
    return result


def all_matchings(g, vertices):
    if not vertices:
        yield ()
        return
    x = vertices & -vertices
    rest = vertices - x
    yield from all_matchings(g, rest)
    for y in bits(rest & g[x]):
        for smaller in all_matchings(g, rest - y):
            yield (x + y,) + smaller


def scores(g):
    """Fixed-payment formula. The local matching number uses a vertex recursion."""
    v = sum(g)

    @lru_cache(maxsize=None)
    def mu(r):
        if not r:
            return 0
        x = r & -r
        return max([mu(r - x)] + [1 + mu(r - x - y) for y in bits(g[x] & r)])

    def evaluate(paid):
        keep = v - paid
        isolated = sum(x for x in bits(keep) if not g[x] & keep)
        n_edges = 0
        for x in bits(keep):
            y = g[x] & keep
            if y.bit_count() == 1 and x < y and g[y] & keep == x:
                n_edges += 1
        return n_edges + mu(paid + isolated)

    return evaluate


def fixed():
    cases = pairs = 0
    for g in all_graphs(5):
        v = sum(g)
        edges = [x + y for x, y in combinations(g, 2) if g[x] & y]
        samples = [(sum(row), row) for row in all_matchings(g, v)]
        score = scores(g)
        for y in subsets(v):
            cases += 1
            keep = [e for e in edges if not y & e]
            best = 0
            for endpoints, row in samples:
                pairs += 1
                if all(e in row or not e & endpoints for e in keep):
                    best = max(best, len(row))
            require(best == score(y))
    print("Fixed deletion sets and matching tests:", cases, pairs)


def deficiency(g, a):
    """Matching shortfall in the two-copy adjacency graph."""
    matched = {}

    def augment(x):
        if x in seen:
            return False
        seen.add(x)
        for y in bits(g[x] & a):
            if y not in matched or augment(matched[y]):
                matched[y] = x
                return True
        return False

    for x in bits(a):
        seen = set()
        augment(x)
    return a.bit_count() - len(matched)


def assignments(g, domain, inactive):
    """Enumerate permutations, accumulating every feasible prescribed arc."""
    vertices = list(bits(domain))
    feasible = False
    possible = {x: 0 for x in vertices}
    for outputs in permutations(vertices):
        if all(g[x] & y or (x == y and x & inactive)
               for x, y in zip(vertices, outputs)):
            feasible = True
            for x, y in zip(vertices, outputs):
                possible[x] |= y
    return feasible and all(
        not g[x] & domain & ~inactive & ~possible[x]
        for x in bits(domain & ~inactive)
    )


def no_bipartite_part(g, p):
    while p:
        a, b = p & -p, 0
        while True:
            x = a | (union_neighbors(g, b) & p)
            y = b | (union_neighbors(g, a) & p)
            if (x, y) == (a, b):
                break
            a, b = x, y
        if not a & b:
            return False
        p &= ~(a | b)
    return True


def domains():
    counts = Counter()
    for g in all_graphs(4):
        v = sum(g)
        nb = {r: union_neighbors(g, r) for r in subsets(v)}
        for c in subsets(v):
            p = c & nb[c]
            inactive = c - p
            old = all(1 - (g[x] & p).bit_count() +
                      deficiency(g, p & ~(x | g[x])) < 0 for x in bits(p))
            no_part = no_bipartite_part(g, p)
            dom_test = {}
            ind_test = {}
            for w in subsets(v - c):
                counts["domains"] += 1
                dom_test[w] = assignments(g, c + w, inactive)
                if w & nb[w]:
                    ind_test[w] = True
                    continue
                choices = [s + w for s in subsets(p) if not nb[s + w] & (s + w)]
                value = max(s.bit_count() - (nb[s] & c).bit_count() for s in choices)
                y = nb[w] & c
                predicted = w.bit_count() - y.bit_count() + deficiency(g, p & ~y)
                require(value == predicted)
                ind_test[w] = all((nb[s] & c).bit_count() >=
                                  s.bit_count() + bool(nb[s] & p) for s in choices)
                counts["independent hole sets"] += 1
                if not w:
                    require(old == ind_test[w])
                if old:
                    require(ind_test[w] == (value < 0 if y & p else value <= 0))
            for w in subsets(v - c):
                expansion = all(ind_test[u] for u in subsets(w))
                permutation = no_part and all(dom_test[u] for u in subsets(w))
                require(expansion == permutation)
                counts["expanding domains"] += expansion
    print("Four-position graphs:", sorted(counts.items()))


def weights():
    """For strict expansion on the active graph, compare Theorem 5's
    guaranteed gain to the exact optimum over all larger deletion sets.
    A hole set available for Y remains available for every larger set.
    """
    graphs = cases = improvements = 0
    for g in all_graphs(5):
        v = sum(g)
        p = union_neighbors(g, v)
        if any(s and not s & union_neighbors(g, s) and
               union_neighbors(g, s).bit_count() <= s.bit_count() for s in subsets(p)):
            continue
        graphs += 1
        score = scores(g)
        values = {s: score(s) - s.bit_count() for s in subsets(v)}
        for y in subsets(v):
            cases += 1
            rest = p & ~y
            gain = -y.bit_count()
            while rest:
                part = rest & -rest
                while part != (part | (union_neighbors(g, part) & rest)):
                    part |= union_neighbors(g, part) & rest
                rest -= part
                if no_bipartite_part(g, part):
                    continue
                edges = [x + z for x, z in combinations(bits(part), 2) if g[x] & z]
                b2 = max(mask.bit_count() for mask in range(1 << len(edges))
                         if all(sum(bool(x & e) for i, e in enumerate(edges)
                                    if mask >> i & 1) <= 2 for x in bits(part)))
                gain += part.bit_count() - b2
            improvements += gain > values[y]
            require(gain <= max(values[y + extra] for extra in subsets(v - y)))
    print("Bipartite weights, graphs / deletion sets / strict improvements:",
          graphs, cases, improvements)


def weighted():
    y = (1 << 5) - 1
    t = ((1 << 13) - 1) - y
    tree = [(5, 6), (5, 7), (5, 8), (5, 9), (7, 10), (8, 11), (9, 12)]
    cross = [(a, b) for a in range(5) for b in range(5, 13)]
    old = graph(13, tree + cross)
    score = scores(old)
    require(min(w.bit_count() - score(w) for w in subsets(y + t) if w) == 1)
    require(score(y) == 0 and score(y + (1 << 5)) == 5)
    b2 = max(mask.bit_count() for mask in range(1 << len(tree))
             if max(Counter(v for i, edge in enumerate(tree)
                            if mask >> i & 1 for v in edge).values(), default=0) <= 2)
    require(b2 == 5 and 2 + t.bit_count() - b2 == y.bit_count())
    g = graph(15, tree + cross + [(i, j) for i in range(5) for j in (13, 14)])
    v = sum(g)
    require(all((union_neighbors(g, s) & (y + t)).bit_count() > s.bit_count()
                for s in subsets(v) if s and not union_neighbors(g, s) & s))
    packed = [(5, 6), (7, 10), (8, 11), (9, 12)]
    pay = y + (1 << 5)
    require(all(e in packed or pay & ((1 << e[0]) + (1 << e[1])) for e in tree + cross))
    require(pay.bit_count() == len(packed) + 2)
    print("Weighted example: 8191 nonempty payments, 32767 nonempty position sets.")


def controls():
    # A full permutation and all its arc tests can miss a smaller bad domain.
    g = graph(7, list(combinations(range(5), 2)) + [(5, 6)])
    require(assignments(g, 127, 0) and not assignments(g, 63, 0))
    # One hole alone is safe. Both together create a new edge.
    require(not (g[32] & 31) and not (g[64] & 31) and g[32] & 64)
    # A matched vertex left outside payment need not be isolated.
    g = graph(5, combinations(range(5), 2))
    require(scores(g)(1) == 0 and g[1] & 2 and g[2] & 4)
    # Without the opposite-face deletion the two old tetrahedra still meet.
    first, second = frozenset((0, 1, 2, 3)), frozenset((0, 2, 3, 4))
    h = {r - {v} for r in (first, second) for v in r}
    other = h - {frozenset((1, 2, 3))}
    require(first & second == {0, 2, 3} and all(second - {v} in other for v in second))
    require(any(second - {v} not in other - {first & second} for v in second))
    print("Four negative controls passed.")


if __name__ == "__main__":
    fixed()
    domains()
    weights()
    weighted()
    controls()

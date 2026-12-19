"""Generate all triples and tetrahedra of the balanced seven-part example."""
from collections import Counter
from itertools import combinations, product
from links import require


def faces(row):
    return [row - {x} for x in row]


def check(size):
    parts = [tuple(range(i * size, (i + 1) * size)) for i in range(7)]
    a0, b0, c0, d0, u0, w0, e0 = parts
    special = set(u0 + w0)
    external = set(e0)
    v = set(range(7 * size))
    phi = (2, 3, 1, 0, 0, 1)

    def kind(x):
        return x // size

    def keep(triple):
        i, j, k = sorted(map(kind, triple))
        if k < 6:
            return i < j < k or (i == j and k == phi[i]) or (j == k and i == phi[j])
        if j == 6:
            return 4 <= i < 6
        return i < 4 <= j or i == j < 4

    def simplices():
        return {r for points in combinations(v, 4) for r in [frozenset(points)]
                if all(f in h for f in faces(r))}

    def projection(core):
        present = {x for x in v - core if core | {x} in h}
        g = {x: set() for x in v - core}
        for x, y in combinations(g, 2):
            if all(frozenset((i, x, y)) in h for i in core):
                g[x].add(y)
                g[y].add(x)
        return present, g

    def check_expansion(core):
        present, g = projection(core)
        active = {x for x in present if g[x] & present}
        require(len(active) == 4 * size)
        require(all(g[x] & present == {y for y in active if kind(y) != kind(x)}
                    for x in active))
        # Permutations within each class fixing the core act by automorphisms.
        # Check uniform neighbor sets into the present positions explicitly.
        groups = [set(p) - core - (present - active) for p in parts]
        groups = [group for group in groups if group]
        sizes = {}
        for i, group in enumerate(groups):
            x = min(group)
            require(all(g[x] & present == g[y] & present for y in group))
            deg = len(g[x] & group)
            require(deg in (0, len(group) - 1))
            require(all(len(g[y] & group) == deg for y in group))
            sizes[i] = 1 if deg else len(group)
        for group, other in combinations(groups, 2):
            want = bool(g[min(group)] & other)
            require(all((y in g[x]) == want for x in group for y in other))
        for mask in range(1, 1 << len(groups)):
            idx = [i for i in sizes if mask >> i & 1]
            reps = {min(groups[i]) for i in idx}
            if any(g[x] & reps for x in reps):
                continue
            neighbors = set().union(*(g[x] for x in reps)) & present
            require(len(neighbors) > sum(sizes[i] for i in idx))

    triples = [frozenset(t) for t in combinations(v, 3)]
    h = {t for t in triples if keep(t)}
    start = len(h)
    require(start == 34 * size**3 - 6 * size**2)
    old = simplices()
    require(old == {frozenset(q) for idx in combinations(range(6), 4)
                    for q in product(*(parts[i] for i in idx))})
    mult = Counter(f for row in old for f in faces(row))
    require(set(mult.values()) == {3 * size})
    for t in triples:
        if t not in h:
            require(sum(all(p | {x} in h for p in faces(t)) for x in v - t) >= size)
    for i, j in combinations(range(6), 2):
        check_expansion({parts[i][0], parts[j][0]})
    core = set(u0[:2])
    c, g = projection(core)
    holes = special - core
    require(c == set(a0) and len(holes) > len(c))
    require(all(g[x].isdisjoint(holes) for x in holes))
    for a, b in product(a0, b0):
        c, g = projection({a, b})
        require(c == set(c0 + d0 + u0 + w0))
        require({x for x in g if x not in c and g[x] & c <= special} == external)
        require(all(not g[x] & external for x in external))

    selected = set()

    def move(core, y, z, j):
        nonlocal h
        c, g = projection(core)
        require(y <= c and z.isdisjoint(c))
        require(all(not g[x] & (z | (c - y)) for x in z))
        ends = {x for e in j for x in e}
        require(len(ends) == 2 * len(j))
        require(all(b in g[a] and {a, b} <= c for a, b in j))
        require(all(not g[x] & (c - y) for x in ends - y))
        rows = {frozenset(core | {a, b}) for a, b in j}
        require(all(f in h for row in rows for f in faces(row)))
        require(rows <= old and not rows & selected)
        selected.update(rows)
        delete = {frozenset(core | {x}) for x in y}
        delete.update(frozenset((i, a, b)) for i in core for a, b in j)
        add = {frozenset(core | {x}) for x in z}
        require(delete <= h and len(delete) == 3 * len(rows) + len(add))
        h = (h - delete) | add

    def stage(p, q, r, s, y, z):
        for i, x in enumerate(p):
            for j, t in enumerate(q):
                matching = [(a, s[(i + j + k) % size]) for k, a in enumerate(r)]
                move({x, t}, y, z, matching)

    stage(a0, b0, u0, w0, special, external)
    first = simplices()
    require(first == {r for r in old if not (r & set(a0) and r & set(b0) and r & special)
                      and not (r & set(a0 + b0) and r & set(u0) and r & set(w0))})
    stage(a0, b0, c0, d0, set(d0), set())
    second = simplices()
    require(second == {frozenset(r) for r in product(c0, d0, u0, w0)})
    stage(u0, w0, c0, d0, set(d0), set())
    require(not simplices() and len(selected) == 3 * size**3)
    require(len({f for row in selected for f in faces(row)}) == 4 * len(selected))
    require(len(h) == start - 3 * len(selected))
    print(size, len(v), start, len(old), len(first), len(second), len(selected), len(h))


if __name__ == "__main__":
    print("l n h initial after-first after-second packed final-size")
    for l in (3, 4, 5):
        check(l)

"""Incidence checks for Sections 18--20, on small numbers of groups.
The lower bound on k used for the estimates is not needed for this geometry.
"""
from collections import Counter, defaultdict
from itertools import product, permutations

from instance import System, check


def audit(r, b, k):
    s = System(r, b, k)
    pools = [[('u', i, sign, j) for j in range(b) for sign in (-1, 1)]
             for i in range(s.m)]
    arcs = [('x', i, j, h) for i, j in permutations(range(k), 2)
            for h in range(b)]
    terminals = [('a', i, h) for i in range(k) for h in range(b)]
    # At most one extra point is needed. All extra Z points are equivalent.
    ground = terminals + arcs + sum(pools, []) + [('z', 0)]

    def role(f):
        return s.label(tuple(a[:-1] for a in f))

    faces = {frozenset(u + (a, x)): role(u + (a, x))
             for u in product(*pools) for a in terminals for x in arcs}
    src = {f for f in faces if faces[f] == 'source'}
    dst = {f for f in faces if faces[f] == 'destination'}
    d = (2*b)**s.m * k*b * s.t
    check(len(src) == len(dst) == d)

    def positive(f):
        return any(p[:3] == ('u', 0, 1) for p in f)

    def active(f):
        if f in faces:
            return f in (dst if positive(f) else src)
        return role(f) == 'fixed'

    deg = defaultdict(Counter)
    load = Counter()
    witnesses = Counter()
    # Enumerate candidates from the destination end and inspect every face.
    for f in dst:
        for v in ground:
            if v in f:
                continue
            row = f | {v}
            others = [row - {w} for w in f]
            if active(f) and all(active(z) for z in others):
                blocks = [z for z in others if sum(p[:2] == ('u', 0) for p in z) == 2
                          and role(z) == 'fixed' and not any(p[0] == 'x' for p in z)]
                check(len(blocks) == 1 and positive(blocks[0]))
                witnesses[blocks[0]] += 1
            near = [z for z in others if z in src]
            if not near:
                continue
            check(len(near) == 1)
            g = near[0]
            key = v[0] if v[0] != 'u' else v[1]
            deg[f][key] += 1
            deg[g][key] += 1
            for z in others:
                if z != g:
                    check(role(z) == 'fixed')
                    load[z] += 1
    expected = Counter({'a': b, 'x': s.t})
    expected.update({i: b for i in range(s.m)})
    check(all(deg[f] == expected for f in src | dst))
    edge_count = d * (s.t + b + s.m*b)
    check(sum(load.values()) == edge_count * (r-1))
    check(max(load.values()) == 2*s.t)
    q = (2*b)**(s.m-1) * b*b * k*b
    check(len(witnesses) == q and all(z == s.t for z in witnesses.values()))
    check(d + q == (2*k-1)*q)
    print('r', r, 'b', b, 'groups', k, 'edges', edge_count,
          'max load', max(load.values()), 'extra deletions', q,
          'new rows without these deletions', sum(witnesses.values()))
    s.sorted_label.cache_clear()


if __name__ == '__main__':
    for args in [(3, 1, 5), (3, 2, 4), (4, 2, 4), (5, 1, 4), (6, 1, 3)]:
        audit(*args)

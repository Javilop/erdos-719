"""Direct checks of the heavy-core charging lemma."""
from collections import Counter
from itertools import combinations
from math import comb
from random import Random


def require(condition):
    if not condition:
        raise ArithmeticError("heavy-core check failed")


def subsets(points, r):
    return [frozenset(s) for s in combinations(sorted(points), r)]


def trial(r, n, mode, random):
    points = frozenset(range(n))
    faces = subsets(points, r)
    rows = subsets(points, r+1)
    boundary = {q: set(subsets(q, r)) for q in rows}
    pairs = {f: set(subsets(f, r-1)) for f in faces}
    cores = subsets(points, r-1)
    if mode == 'random':
        h = {f for f in faces if random.randrange(25)}
    elif mode == 'one insertion':
        h = set(faces) - {faces[0]}
    else:
        h = set(faces)
    old = {q for q in rows if boundary[q] <= h}
    completed = Counter()
    for q in rows:
        missing = boundary[q]-h
        if not missing:
            completed.update(boundary[q])
        elif len(missing) == 1:
            completed.update(missing)
    threshold = min(completed[f] for f in faces)
    if not threshold:
        return None
    if mode == 'one row':
        chosen = [rows[0]]
        k = h-boundary[rows[0]]
    elif mode == 'one star':
        a = cores[0]
        x = sorted(points-a)
        chosen = [a | {p, q} for p, q in zip(x[::2], x[1::2])]
        k = h-{f for f in h if a <= f}-set().union(*(boundary[q] for q in chosen))
    elif mode == 'two retained':
        a = cores[0]
        x, y = sorted(points-a)[:2]
        q = a | {x, y}
        chosen = [q]
        k = h - {f for f in h if a <= f} - boundary[q]
        k.update((a | {x}, a | {y}))
    elif mode == 'one insertion':
        a = cores[0]
        chosen = []
        k = h - {f for f in h if a <= f}
        require(a <= faces[0])
        k.add(faces[0])
    else:
        random.shuffle(rows)
        used = set()
        chosen = []
        for q in rows:
            if q in old and random.randrange(7) == 0 and not boundary[q] & used:
                chosen.append(q)
                used.update(boundary[q])
        k = h-used
        # Some stored faces can be retained once all rows meeting them
        # have been blocked at other faces.
        for f in faces:
            if f in used and not any(boundary[f | {v}] - {f} <= k for v in points-f):
                k.add(f)
        for f in faces:
            if f in h or random.randrange(2):
                continue
            if not any(boundary[f | {v}] - {f} <= k for v in points-f):
                k.add(f)
    now = {q for q in rows if boundary[q] <= k}
    require(now <= old)
    packed = set()
    for q in chosen:
        require(q in old and not packed & boundary[q])
        packed.update(boundary[q])
    require(all(not packed & boundary[q] for q in now))
    if mode == 'two retained':
        require(len(packed & k) == 2)
    d, w = h-k, k-h
    da = Counter(a for f in d for a in pairs[f])
    wa = Counter(a for f in w for a in pairs[f])
    heavy = {a for a in cores if r * da[a] >= threshold}
    require(sum(da.values()) == r*len(d) and sum(wa.values()) == r*len(w))
    require(all(pairs[f] & heavy for f in (packed & k) | w))
    groups = {q: heavy & set(subsets(q, r-1)) for q in chosen}
    j = Counter(min(2, len(z)) for z in groups.values())
    require(j[2] <= comb(len(heavy), 2))
    charge = sum(da[a] for a in heavy)
    require((r+1)*j[0]+(r-1)*j[1]+charge <= len(d)+comb(len(heavy), 2))
    require(sum(wa[a] for a in heavy) >= len(w))
    # Different defects at one core force disjoint sets of opposite deletions.
    failures = 0
    for a in heavy:
        stored = [q-a for q in chosen if groups[q] == {a}]
        endpoints = set().union(*stored)
        require(len(endpoints) == 2*len(stored))
        forced = set()
        for x, y in combinations(sorted(points-a), 2):
            f, g = a | {x}, a | {y}
            if f not in k or g not in k or {x, y} in stored:
                continue
            if f not in w and g not in w and not {x, y} & endpoints:
                continue
            opposite = boundary[f | g] - {f, g}
            if opposite <= h:
                require(opposite & d and not opposite & forced)
                forced.update(opposite & d)
                failures += 1
        require(len(forced) <= len(d))
    return [len(heavy), len(d), len(w), j[0], j[1], j[2], failures]


if __name__ == '__main__':
    random = Random(19719)
    for r in (2, 3, 4):
        for mode in ('one row', 'one star', 'two retained', 'one insertion'):
            data = trial(r, 4*r+1, mode, random)
            require(data[{'one row': 3, 'one insertion': 2}.get(mode, 4)] > 0)
            print('r', r, mode, data)
    outputs = [trial(r, r+5, 'random', random) for r in (2, 3, 4) for _ in range(60)]
    valid = [x for x in outputs if x]
    total = [sum(col) for col in zip(*valid)]
    require(total[2] > 0 and total[5] > 0 and total[6] > 0)
    print("Random trials with positive minimum completions:", len(valid), total)

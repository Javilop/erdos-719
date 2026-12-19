"""Implication closures versus direct exhaustive choices. Standard library."""
from itertools import combinations
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("binary test failed")


def closure(seed, arcs):
    reached = seed
    while True:
        extra = 0
        for x, y in arcs:
            if x & reached:
                extra |= y
        if not extra & ~reached:
            return reached
        reached |= extra


def clean(x, bans):
    return not any(x & edge == edge for edge in bans)


def all_systems():
    v = [1, 2, 4]
    arcs = [(x, y) for x in v for y in v if x != y]
    bans = v + [x | y for x, y in combinations(v, 2)]
    count = feasible = 0
    for system in range(1 << (len(arcs) + len(bans))):
        a = [e for i, e in enumerate(arcs) if system >> i & 1]
        b = [e for i, e in enumerate(bans) if system >> (len(arcs) + i) & 1]
        good = [x for x in range(8) if clean(x, b)
                and all(not x & u or x & v for u, v in a)]
        for seed in range(8):
            count += 1
            choices = [x for x in good if x & seed == seed]
            reach = closure(seed, a)
            require(clean(reach, b) == bool(choices))
            if choices:
                feasible += 1
                require(reach in choices and all(x & reach == reach for x in choices))
    print("Three blocks, systems / seeds / feasible seeds:", 4096, count, feasible)


def instances():
    random = Random(19719)
    tested = proposals = changed = 0
    for r in range(2, 6):
        n = r + 4
        points = list(range(n))
        faces = list(combinations(points, r))
        frontier = {q: set(combinations(q, r)) for q in combinations(points, r+1)}
        for _ in range(150):
            tested += 1
            random.shuffle(points)
            blocks = {f: 1 << min(map(points.index, f)) for f in faces}
            h = {f for f in faces if random.randrange(6) < 4}
            k = set()
            for i in range(n-r+1):
                group = [f for f in faces if blocks[f] == 1 << i]
                current = len(set(group) & h)
                k.update(random.sample(group, random.randint(current, len(group))))
            old = {q for q, row in frontier.items() if row <= h}
            arcs, bans = [], []
            for q, row in frontier.items():
                touching = sorted({blocks[f] for f in row})
                require(len(touching) <= 2)
                if q in old:
                    continue
                x, y = touching[0], touching[-1]
                for mask in {x, y, x | y}:
                    if all(f in (k if mask & blocks[f] else h) for f in row):
                        if mask == x | y:
                            bans.append(mask)
                        else:
                            arcs.append((mask, mask ^ (x | y)))
            true_ok = set()
            shrinking = False
            for mask in range(1 << (n-r+1)):
                proposals += 1
                hh = {f for f in faces if f in (k if mask & blocks[f] else h)}
                require(len(hh) >= len(h))
                now = {q for q, row in frontier.items() if row <= hh}
                if now <= old:
                    true_ok.add(mask)
                    if len(hh) > len(h) or now < old:
                        shrinking = True
                predicted = closure(mask, arcs) == mask and clean(mask, bans)
                require(predicted == (now <= old))
            seeds = {blocks[f] for q in old for f in frontier[q] - k}
            seeds.update(x for x in set(blocks.values())
                         if sum(blocks[f] == x for f in k) > sum(blocks[f] == x for f in h))
            require(shrinking == any(clean(closure(x, arcs), bans) for x in seeds))
            changed += shrinking
    print("Simplicial templates / assignments / positive instances:", tested, proposals, changed)


def controls():
    # Pair conflicts alone overlook a required flip.
    require(clean(1, []) and closure(1, [(1, 2)]) != 1)
    # Checking prohibitions before propagation need not suffice.
    require(clean(1, [3]) and not clean(closure(1, [(1, 2)]), [3]))
    # A conflict within a strongly connected component forbids all its flips.
    cyc = [(1, 2), (2, 4), (4, 1)]
    require(all(not clean(closure(x, cyc), [5]) for x in (1, 2, 4)))
    # An arity-three condition can allow every proper subset and reject all three.
    require(all(clean(x, [7]) for x in range(7)) and not clean(7, [7]))
    # Erasing a row does not make all other rows avoid it.
    p, q = frozenset((0, 1, 2)), frozenset((0, 1, 3))
    h = {frozenset(x) for v in (p, q) for x in combinations(v, 2)}
    k = h - {frozenset((0, 2))}
    require(not all(frozenset(x) in k for x in combinations(p, 2)))
    require(all(frozenset(x) in k for x in combinations(q, 2)) and len(p & q) == 2)
    print("Five negative controls passed.")


if __name__ == '__main__':
    all_systems()
    instances()
    controls()

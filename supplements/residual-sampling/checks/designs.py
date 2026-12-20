"""Direct checks of the label sets for the directed loss bound.

The twenty-point construction and the orbit representatives are from
Javi Lopez, active-points, ci/identities.py. The checks here use labelled
pairs of a nonblock and test suitable x separately for each proposed success.
"""
from itertools import combinations as choose
from math import comb


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def double(q, base):
    blocks = {(2*x, 2*x+1, 2*y, 2*y+1) for x, y in choose(range(q), 2)}
    for b in base:
        for i in range(16):
            if i.bit_count() % 2 == 0:
                blocks.add(tuple(2*x+((i >> j) & 1) for j, x in enumerate(sorted(b))))
    return blocks


def ten():
    # Coordinates on the affine plane, and point 9 at infinity.
    def shift(a, b, x, y):
        return 3*((a+x) % 3) + ((b+y) % 3)
    blocks = set()
    for a in range(3):
        for b in range(3):
            for x, y in ((1, 0), (0, 1), (1, 1), (1, 2)):
                blocks.add(frozenset((9, *(shift(a,b,i*x,i*y) for i in range(3)))))
            for r in (1, 2):
                blocks.add(frozenset(shift(a,b,x,y) for x in range(3)
                                     for y in range(3) if (x*x+y*y) % 3 == r))
    need(len(blocks) == 30, "base on ten points")
    return blocks


def system(q):
    if q == 16:
        return {b for b in choose(range(q), 4) if b[0] ^ b[1] ^ b[2] == b[3]}
    if q == 20:
        return double(10, ten())
    if q == 28:
        starts = [(0,1,2,4), (0,2,3,7), (0,1,7,8), (3,4,7,9), (5,6,7,8),
                  (0,4,7,10), (2,4,7,8), (0,5,7,9), (1,6,7,9), (2,6,7,10),
                  (1,5,7,10), (3,7,8,10), (7,9,10,11)]
        base = {tuple(sorted(7*(x//7)+(x+i)%7 for x in b))
                for i in range(7) for b in starts}
        need(len(base) == 91, "base on fourteen points")
        return double(14, base)
    if q == 22:
        starts = [(0,7,14,21), (0,1,3,21), (0,4,12,21), (0,5,11,21), (0,1,4,10),
                  (0,1,15,18), (0,2,8,14), (0,2,6,10), (0,1,7,12), (0,1,2,17),
                  (0,1,5,8), (0,1,6,14), (0,1,13,19), (0,1,9,11), (0,3,8,12),
                  (0,3,10,13), (0,2,5,7), (0,2,4,11), (0,4,9,14)]
    elif q == 26:
        starts = [(0,1,2,21), (0,1,5,23), (0,2,4,11), (0,4,8,18), (0,2,6,17),
                  (0,2,10,19), (0,1,3,17), (0,1,8,19), (0,1,6,18), (0,1,11,14),
                  (0,1,4,12), (0,5,10,18), (0,1,9,25), (0,1,10,15), (0,5,11,25),
                  (0,2,14,20), (0,2,13,18), (0,2,15,25), (0,2,8,12), (0,2,5,22),
                  (0,1,7,22), (0,1,13,16), (0,3,6,19), (0,3,9,18), (0,3,21,25),
                  (0,4,9,13)]
    else:
        raise ValueError("order")
    m = q-1
    return {tuple(sorted(m if x == m else (x+i) % m for x in b))
            for i in range(m) for b in starts}


def matching(q, blocks):
    vertices = set(range(q))
    mate = {pair: {} for pair in choose(range(q), 2)}
    for b in blocks:
        need(len(set(b)) == 4 and set(b) <= vertices, "bad block")
        for pair in choose(sorted(b), 2):
            x, y = sorted(set(b) - set(pair))
            row = mate[pair]
            need(x not in row and y not in row, "repeated triple")
            row[x], row[y] = y, x
    for p, row in mate.items():
        need(set(row) == vertices - set(p), "missing triple")
        need(all(row[row[x]] == x != row[x] for x in row), "not a matching")
    return mate


def labelled(q):
    vertices = set(range(q))
    blocks = system(q)
    mate = matching(q, blocks)
    need(len(blocks)*4 == comb(q, 3), "block count")
    g = q-8 if q == 16 else q-10
    least, common = q, q
    count = 0
    example = None
    for b in choose(range(q), 4):
        if b in blocks:
            continue
        occ = set(b)
        y = set()
        for x, u, v in choose(b, 3):
            y.add(mate[x, u][v])
        need(len(y) == 4 and y.isdisjoint(occ), "four completing positions")
        ordinary = vertices - occ - y
        by_pair = {}
        for pair in choose(b, 2):
            m = mate[pair]
            good = ordinary.intersection(m[x] for x in ordinary)
            # Since the matching is involutive this is precisely the set
            # of ordinary x having an ordinary mate for the indicated pair.
            least = min(least, len(good))
            need(len(good) >= g, "insufficient ordinary positions")
            by_pair[pair] = good
            count += 2
        for extra in b:
            h = tuple(t for t in b if t != extra)
            keys = list(choose(h, 2))
            joint = set.intersection(*(by_pair[p] for p in keys))
            if len(joint) < common:
                common = len(joint)
                if q == 20:
                    example = (b, extra, tuple(tuple(sorted(ordinary-by_pair[k])) for k in keys))
            for x in ordinary:
                zs = {mate[p][x] for p in keys}
                need(len(zs) == 3 and x not in zs and zs.isdisjoint(occ),
                     "three distinct positions")
    need(count == 12*(comb(q, 4)-len(blocks)), "nonblock count")
    need(least == g, "sharp single-index minimum")
    try:
        matching(q, blocks - {min(blocks)})
    except ValueError as ex:
        need(str(ex) == "missing triple", "wrong reason")
    else:
        raise ValueError("deleted block accepted")
    print(q, len(blocks), count, least, common)
    if q == 20:
        need(common < g, "simultaneous restriction not detected")
        print("example B, b, excluded x for the three pairs", example)


if __name__ == "__main__":
    print("q, blocks, ordered (B,b,j), min single, min common")
    for size in (16,20,22,26,28):
        labelled(size)
    print("Five deletions and the simultaneous restriction detected.")

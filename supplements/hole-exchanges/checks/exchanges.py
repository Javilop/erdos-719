"""Compare projected checks with full simplex and packing calculations."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from links import all_matchings, bits, graph, require, subsets


def mask(s):
    return sum(1 << x for x in s)


def check(n, r, seed=None):
    v = (1 << n) - 1
    faces = {mask(s): 1 << i for i, s in enumerate(combinations(range(n), r))}
    rows = {mask(s): 1 << i for i, s in enumerate(combinations(range(n), r + 1))}
    boundary = {b: sum(faces[t - x] for x in bits(t)) for t, b in rows.items()}
    meet = {b: sum(c for c, labels in boundary.items() if labels & cur)
            for b, cur in boundary.items()}

    @lru_cache(maxsize=16384)
    def full(h):
        return sum(b for b, labels in boundary.items() if not labels & ~h)

    @lru_cache(maxsize=16384)
    def packing(f):
        if not f:
            return 0
        b = f & -f
        return max(packing(f - b), 1 + packing(f & ~meet[b]))

    def cores():
        for core in combinations(range(n), r - 1):
            a = mask(core)
            x = v - a
            opp = {i + j: sum(faces[a - u + i + j] for u in bits(a))
                   for i, j in combinations(bits(x), 2)}
            yield a, x, opp

    data = list(cores())
    if seed is None:
        inputs = range(1 << len(faces))
    else:
        rng = Random(seed)
        inputs = [sum(b for b in faces.values() if rng.randrange(10) < p)
                  for p in (4, 6, 8, 9, 10) for _ in range(10)]
    counts = Counter()
    for h in inputs:
        f = full(h)
        counts["inputs"] += 1
        for a, x, opp in data:
            c = sum(w for w in bits(x) if h & faces[a + w])
            z = x - c
            b = [e for e, labels in opp.items() if not labels & ~h]
            g = graph(n, [(i.bit_length() - 1, j.bit_length() - 1)
                          for e in b for i, j in [tuple(bits(e))]])
            old_pairs = [e for e in b if not e & z]
            for j in all_matchings(g, c):
                pack = sum(rows[a + e] for e in j)
                require(not pack & ~f and packing(pack) == len(j))
                opposite = sum(opp[e] for e in j)
                touched = 0
                for bit in bits(pack):
                    touched |= meet[bit]
                ends = sum(j)
                for y in subsets(c):
                    old_ok = all(e in j or e & y or not e & ends for e in old_pairs)
                    removed = sum(faces[a + w] for w in bits(y)) | opposite
                    for w in subsets(z):
                        counts["trials"] += 1
                        new_ok = all(not (e & w) or e & ~(w | (c - y)) for e in b)
                        new_h = (h & ~removed) | sum(faces[a + p] for p in bits(w))
                        new_f = full(new_h)
                        real_ok = not (new_f & (~f | touched))
                        require(real_ok == (old_ok and new_ok))
                        if not real_ok:
                            continue
                        counts["valid"] += 1
                        gain = len(j) + w.bit_count() - y.bit_count()
                        require(new_h.bit_count() == h.bit_count() - r * len(j) + gain)
                        require(packing(new_f) + len(j) <= packing(f))
                        if gain < 0 or (not gain and new_f == f):
                            continue
                        counts["progress"] += 1
                        if w and j:
                            counts["mixed"] += 1
                        require(new_h.bit_count() - r * packing(new_f) >=
                                h.bit_count() - r * packing(f) + gain)
    print(n, r, *(counts[k] for k in ("inputs", "trials", "valid", "progress", "mixed")))


if __name__ == "__main__":
    print("n r inputs trials valid progressive mixed-progressive")
    check(5, 2)
    check(5, 3)
    check(5, 4)
    check(7, 4, 719)
    check(7, 5, 720)

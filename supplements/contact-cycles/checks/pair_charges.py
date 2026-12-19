"""The local charge for two distinct pairs in the proof of Theorem 1."""
from collections import Counter
from itertools import combinations
from circuits import (candidates, cycles, faces, need, paid, shadow, support)
from savings import classify

def charge(c):
    boundary = paid(c)
    active = shadow(c)
    free = active - boundary
    table = dict(candidates(c))
    if set().union(*table.values()) != free:
        return Counter()

    ext, internal = classify(c)
    larger = sum(len(v) == 4 for v in table.values())
    r = len(ext) + 2*larger - len(c)
    need(r >= 0 and r + len(internal) <= len(c), "position count")
    freq = Counter(f for t in ext for f in faces(t) - table[t])
    need(all(f not in active for f in freq), "a spare face touches the cycle")
    # At least one of the tested pairs occurs in a paid triple.
    # The other can use two points outside the support of the cycle.
    left = {f - {x} for f in boundary for x in f}
    ground = sorted(support(c))
    ground.extend([max(ground)+1, max(ground)+2])
    right = [frozenset(t) for t in combinations(ground, 2)]
    result = Counter()
    for a in sorted(left, key=sorted):
        for b in right:
            if a == b or (b in left and sorted(a) > sorted(b)):
                continue
            result["pairs"] += 1
            rest = sum(not (a < h or b < h) for h in boundary - set(internal))
            if 2*rest >= r:
                continue
            result["restricted"] += 1
            for f, count in freq.items():
                if a < f or b < f:
                    continue
                total = 0
                for k in (a, b):
                    size = len(f - k)
                    need(size in (2, 3), "point count")
                    hit = sum((k | {x}) in active for x in f - k)
                    total += (6 // size)*hit
                need(3*count <= total, "insufficient local charge")
                result["faces"] += 1
    return result

def check_charges():
    for n in (4, 6, 8):
        result = Counter()
        for c in cycles(n):
            result.update(charge(c))
        print("Two pairs", n, "choices", result["pairs"],
              "restricted", result["restricted"], "faces", result["faces"])

if __name__ == "__main__":
    check_charges()

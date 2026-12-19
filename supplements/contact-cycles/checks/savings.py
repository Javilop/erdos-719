"""Finite local claims for saving one or two faces from the initial payment."""
from collections import Counter, defaultdict
from itertools import combinations
from circuits import (candidates, cycles, faces, need, paid, row, shadow, support, touch)

def classify(c):
    boundary = paid(c)
    free = shadow(c) - boundary
    ext = set()
    internal = defaultdict(set)
    for q in combinations(sorted(support(c)), 4):
        t = row(*q)
        if t in c:
            continue
        p = faces(t) & boundary
        inc = min(sum(touch(t, u) for u in side) for side in (c[::2], c[1::2]))
        if len(p) == 1 and inc >= 2:
            internal[next(iter(p))].add(t)
            need(len(faces(t) & free) >= 2, "short internal witness")
        if not p and inc and len(faces(t) & free) <= 3:
            need(len(faces(t) & free) >= 2, "short external witness")
            ext.add(t)
    return ext, dict(internal)

def weight(k, t, local):
    if len(local) == 4:
        return 2
    a = sum(len(f & k) for f in local)
    b = sum(len(f & k) for f in faces(t) - local)
    need(a + b == 3*len(t & k), "bad incidence count")
    return 1 + (a > b) - (a < b)

def edge_list(data, active, freq):
    """A pair of endpoints with a local face as witness for that edge."""
    for x, y in combinations(data, 2):
        hit = data[x] & data[y]
        for f in hit:
            yield x, y, f
    for h, items in active.items():
        if len(items) == 1:
            t = next(iter(items))
            for u, local in data.items():
                for f in faces(t) & local:
                    if freq[f] == 1:
                        yield h, u, f

def witnesses(c, k, data, ext, internal, freq):
    eligible = {f: items for f, items in internal.items() if not k < f}
    q = sum(k < f for f in paid(c))
    larger = sum(len(value) == 4 for value in data.values())
    excess = q + len(eligible) + len(ext) + 2*larger - 2*len(c)
    if excess <= 0:
        return 0
    bound = {t: weight(k, t, local) for t, local in data.items()}
    bound.update({f: 2 for f in eligible})
    labels = sorted(set(f for x, y, f in edge_list(data, eligible, freq)), key=sorted)
    bag = {f: [] for f in labels}
    for x, y, f in edge_list(data, eligible, freq):
        bag[f].append((x, y))

    def find(j, missing):
        if not missing:
            return []
        if len(labels)-j < missing:
            return None
        f = labels[j]
        for x, y in bag[f]:
            if min(bound[x], bound[y]) > 0:
                bound[x] -= 1
                bound[y] -= 1
                found = find(j+1, missing-1)
                bound[x] += 1
                bound[y] += 1
                if found is not None:
                    return found + [(x, y, f)]
        return find(j+1, missing)

    found = find(0, 2*excess)
    need(found is not None and len(found) == 2*excess, "local list too short")
    need(len({f for x, y, f in found}) == len(found), "repeated face")

    # Verify a concrete list directly, without relying on optimality.
    uses = Counter()
    for x, y, f in found:

        uses.update((x, y))
        if x not in data:
            x, y = y, x
        need(x in data and f in data[x], "first candidate misses the face")
        if y in data:
            need(x != y and f in data[y] and freq[f] == 2, "bad pair of candidates")
        else:
            need(y in eligible and len(eligible[y]) == 1 and freq[f] == 1,
                 "unforced witness")
            need(f in faces(next(iter(eligible[y]))), "missing internal incidence")
    need(all(count <= bound[x] for x, count in uses.items()), "capacity exceeded")
    return 2*excess

def check_savings():
    for n in (4, 6, 8):
        counted = Counter()
        for c in cycles(n):
            data = dict(candidates(c))
            ext, internal = classify(c)
            larger = sum(len(value) == 4 for value in data.values())
            need(len(ext)+2*larger+len(internal) <= 2*n, "failed position count")
            counted["forms"] += 1
            freq = Counter(f for labels in data.values() for f in labels)
            need(max(freq.values(), default=0) <= 2, "multiplicity")
            if len(freq) == 2*n:
                counted["full"] += 1
                need(ext == {t for t, v in data.items() if len(v) == 2}, "external profiles")
                need(all(len(v) <= 2 for v in internal.values()), "too many witnesses")
            cores = {p - {x} for p in paid(c) for x in p}
            for k in cores:
                count = witnesses(c, k, data, ext, internal, freq)
                if n == 6 and len(freq) <= 2*n-4:
                    need(count == 0, "six-cycle reserve used")
                counted["cores"] += 1
                counted["positive"] += (count > 0)
                counted["edges"] += count
        print("Savings", n, "forms", counted["forms"], "full", counted["full"],
              "pairs", counted["cores"], "positive", counted["positive"],
              "edges checked", counted["edges"])

if __name__ == "__main__":
    check_savings()

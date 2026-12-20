"""Cross-check the residual packing criterion in the paper.

The generator uses sorted predecessors and slope searches. This check tries
all eight ways to lower the other degrees by at most one, and evaluates each
conjugate by direct maximization over all its nodes.
"""
from itertools import combinations_with_replacement as multi, product
from math import perm, prod, comb
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from residual import K, weights


def need(test, message):
    if not test:
        raise ValueError(message)


CASES = ((16,16), (17,16), (18,16), (20,20), (22,22),
         (23,22), (24,22), (26,26), (28,28))


def row(n, q, d, r):
    # Return integer T and Psi values. Product units are 1/(n-4)_8.
    values = sorted(r, reverse=True)
    predictors = []
    for u in (n-10, n-7):
        total = 0
        for j in range(3):
            part = values[j]
            for i in range(2):
                part *= u-i if i >= j else max(0, u-i-values[i])
            total += part
        predictors.append(total)
    predictors.append(sum(r))

    den = perm(n-4, 8)
    free = sorted((*r, d-1), reverse=True)
    ways = prod(max(0, n-6-v-i) for i, v in enumerate(free))
    ordinary = (q-4)*(q-10+2*(q == 16))*ways
    one = (n-q)*(q-4)*max(0, n-5-d)*(den // (perm(n-4, 3)*perm(n-7, 2)))
    two = ((n-q)*(q-4)*max(0, n-6-max(r))*(den // perm(n-4, 3))
           + perm(n-q, 2)*(den // perm(n-4, 2)))
    return predictors, (ordinary, one, two)


def direct_curve(data):
    pairs = sorted(set(data))
    points = []
    running = None
    for x, val in pairs:
        if points and x == points[-1][0]:
            continue
        if not points:
            y = 0
        else:
            val = min(val, running)
            y = points[-1][1] + (x-points[-1][0])*(val+running)
        points.append((x, y))
        running = val

    def score(x):
        for i, (z, h) in enumerate(points):
            if z == x:
                return h
            if z > x:
                u, v = points[i-1]
                need(u < x, 'range')
                need((h-v) % (z-u) == 0, 'nonintegral slope')
                return v + (x-u)*((h-v)//(z-u))
        raise ValueError('range')

    def transfer(a):
        return max(y-2*a*x for x, y in points)
    return score, transfer


def audit(n, q, wt, prev):
    size = n-4
    need(K == 10**14, "scale")
    need(list(sorted(wt)) == list(multi(range(size+1), 4)), "profiles")
    need(all(type(v) is int for v in wt.values()), "integrality")
    den = 2*perm(n-4, 8)
    gains = {t: 0 for t in wt}

    def sort(*a):
        return tuple(sorted(a))

    h = {}
    shape = list(multi(range(size+1), 3))
    for d in range(1, size+1):
        for s in shape:
            p, b = sort(d, *s), sort(d-1, *s)
            value = 19*(prev[b]-prev[p])//20
            if d > 1:
                value = min(value, h[d-1, s])
            for i, v in enumerate(s):
                if v:
                    t = sort(*s[:i], v-1, *s[i+1:])
                    value = min(value, h[d, t])
            need(0 <= value <= wt[b]-wt[p], 'marginal')
            h[d, s] = value

        info = {r: row(n, q, d, r) for r in multi(range(size), 3)}
        curves = []
        for j in range(3):
            data = []
            for u in range(size):
                scores, factors = info[u, u, u]
                data.append((scores[j], factors[j]*h[d, (u+1,)*3]))
            curves.append(direct_curve(data))

        for s in shape:
            candidates = set()
            for steps in product((0, 1), repeat=3):
                r = tuple(sorted(x-y for x, y in zip(s, steps)))
                if 0 <= r[0] and r[2] <= n-5:
                    candidates.add(r)
            least = None
            for r in candidates:
                scores, factors = info[r]
                val = sum(f(x)-g(h[d, s]*y) for x, y, (f, g) in zip(scores, factors, curves))
                if least is None or val < least:
                    least = val
            p = sort(d, *s)
            gains[p] += p.count(d)*d*least

    for p, extra in gains.items():
        total = perm(n-4, 4)
        safe = prod(max(0, n-4-i-v) for i, v in enumerate(sorted(p, reverse=True)))
        cost = total + (q-4)*(total-safe) + (n-q)*sum(p)*(total//(n-4))
        need(0 <= wt[p]*den*cost <= total*(K*den+extra), 'residual test')
    return len(gains)


def mutations(n, q, wt, prev):
    # The origin has no gains and w0=1. Raising its weight by a
    # single unit in scale K must violate (7). Raising the marginal
    # while keeping the final weights fixed tests (5) instead.
    z = (0,0,0,0)
    for reason, changes in (("profiles", 0), ("residual test", 1), ("marginal", 2)):
        current, previous = wt.copy(), prev.copy()
        if changes == 0:
            del current[z]
        elif changes == 1:
            current[z] += 1
        else:
            previous[z] += 2*K
        try:
            audit(n, q, current, previous)
        except ValueError as ex:
            need(str(ex) == reason, "unexpected failed check")
        else:
            raise ValueError("undetected mutation")


if __name__ == '__main__':
    count = 0
    print("N q number min sum SHA256 of integer weights")
    for n, q in CASES:
        prev = weights(n, q, 5)
        wt = weights(n, q, 6)
        k = audit(n, q, wt, prev)
        need(k == comb(n, 4), "cardinality")
        count += k
        if n == 16:
            mutations(n, q, wt, prev)
        digest = sha256("".join(f"{wt[t]}\n" for t in sorted(wt)).encode()).hexdigest()
        print(n, q, k, min(wt.values()), sum(wt.values()), digest, flush=True)
    need(count == 74326, "aggregate count")
    print(count, "profiles checked and three invalid inputs rejected.")

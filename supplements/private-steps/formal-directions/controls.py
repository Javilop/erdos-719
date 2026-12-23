"""Small checks on the direction criterion and actual face construction."""
from itertools import combinations


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def touch(x, y):
    return len(x & y) >= len(x) - 1


def packing(rows):
    return all(not touch(x, y) for x, y in combinations(rows, 2))


def maximum(fam, m):
    return set(m) <= fam and packing(m) and not any(
        packing(r) for r in combinations(fam, len(m) + 1))


def owners(t, m):
    return {i for i, u in enumerate(m) if touch(t, u)}


def direction(u, v, p, q):
    return ((u - v) & q) or ((u - v) & p)


def contacts(m, p):
    return [(i, j) for i, j in combinations(p, 2)
            if len(m[i] & m[j]) + 2 == len(m[i]) and touch(p[i], p[j])]


def feasible(k, m, p, c):
    if any(len(c[i]) > k - 3 for i in p):
        return False
    return all(direction(m[i], m[j], p[i], p[j]) <= c[i] or
               direction(m[j], m[i], p[j], p[i]) <= c[j] for i, j in contacts(m, p))


def pay(m, p, c, extra=True):
    out = set()
    for i, u in enumerate(m):
        j = frozenset()
        if i in p:
            j = frozenset(sorted((u & p[i]) - c[i])[-2:])
            check(len(j) == 2, "cannot reserve two deletions")
            if extra:
                out.add((u | p[i]) - j)
        out.update(u - {x} for x in u - j)
    return out


def missed(fam, faces):
    return {t for t in fam if not any(g <= t for g in faces)}


def passes(k, fam, m, p, c):
    check(maximum(fam, m), "maximum")
    check(all(len(t) == k for t in fam), "rank")
    check(all(t in fam - set(m) and owners(t, m) == {i} for i, t in p.items()), "private")
    check(feasible(k, m, p, c), "assign")
    faces = pay(m, p, c)
    check(all(len(g) == k - 1 for g in faces), "face sizes")
    check(len(faces) <= (k - 1) * len(m) + len(m) - len(p), "cost")
    check(not missed(fam, faces), "cover")


def repeated(k):
    # All selected private rows touch each other. Each owner needs
    # only one distinct direction, regardless of its degree.
    n = 2 * (k - 3) + 2
    core = frozenset(range(k - 2))
    m = [core | {k + 2*i, k + 2*i+1} for i in range(n)]
    p = {i: core | {k + 2*i, -1} for i in range(n)}
    c = {i: {k + 2*i} for i in p}
    t = core | {k+1, k+3}
    fam = set(m) | set(p.values()) | {t}
    passes(k, fam, m, p, c)
    check(len(contacts(m, p)) > n * (k - 3), "degree bound still possible")
    step = [p[0], *m[1:]]
    check(packing(step) and not any(owners(x, step) == {2} for x in fam - set(step)),
          "expected an empty position after one step")
    unassigned = {i: set() for i in p}
    check(not feasible(k, m, p, unassigned), "lost direction accepted")
    check(missed(fam, pay(m, p, unassigned)) == {t}, "expected uncovered request")


def top(k):
    v = frozenset(range(k))
    p = {0: (v - {0}) | {k}}
    c = {0: set()}
    fam = {(v | {k}) - {j} for j in range(k + 1)}
    passes(k, fam, [v], p, c)
    check(missed(fam, pay([v], p, c, extra=False)), "missing internal payment")
    out = frozenset(range(2*k, 3*k))
    check(not maximum(fam | {out}, [v]) and missed(fam | {out}, pay([v], p, c)) == {out},
          "nonmaximum accepted")
    passes(k, fam | {out}, [v, out], p, c)
    check(not feasible(k, [v], p, {0: set(range(k-2))}), "budget accepted")


def labels(k):
    # All four common neighbors for a canonical pair U,V.
    # Enumerate contacts directly; fresh tip names can coincide.
    core = frozenset(range(k - 2))
    u, v = core | {k-2, k-1}, core | {k, k+1}
    ground = frozenset(range(k + 4))
    def private(x, y):
        return [w for a in x for b in ground - x
                if not touch((w := (x - {a}) | {b}), y)]
    checked = 0
    for p in private(u, v):
        for q in private(v, u):
            if not touch(p, q):
                continue
            d = direction(u, v, p, q)
            check(len(d) <= 1, "too many directions")
            for x in u - v:
                for y in v - u:
                    t = core | {x, y}
                    if not touch(t, p) and not touch(t, q):
                        check(u - t == d, "wrong deletion")
                        checked += 1
    return checked


def paper_example(k):
    # Section 12 of private-steps. Distinct indices j use distinct 3,4,6.
    h = frozenset(range(10, k + 9))
    m, p, c, fam = [], {}, {}, set()
    for i, j in enumerate(sorted(h)):
        r = h - {j}
        a, b, d = (100 + 3*i + t for t in range(3))
        part = [r | q for q in ({2,a}, {5,d}, {2,b}, {b,5}, {2,5}, {a,d})]
        check(not any(packing(rows) for rows in combinations(part, 3)), "block maximum")
        p[len(m)] = part[2]
        p[len(m)+1] = part[3]
        c[len(m)] = {2}
        c[len(m)+1] = set()
        m.extend(part[:2])
        fam.update(part)
    # The per-block upper bound is attained in all blocks at once.
    check(packing(m) and len(m) == 2*len(h), "block packing")
    check(all(owners(q, m) == {i} for i, q in p.items()), "block privacy")
    check(feasible(k, m, p, c), "block plan")
    a = pay(m, p, c)
    check(len(a) <= len(m) * (k-1) and not missed(fam, a), "block cover")


if __name__ == "__main__":
    for k in range(3, 7):
        top(k)
        if k >= 4:
            repeated(k)
    for k in (4, 5, 6, 12):
        paper_example(k)
    total = sum(labels(k) for k in range(3, 13))
    print("PASS 15 actual covers including 4 section-12 examples, 15 negative controls,", total, "forced deletions")

"""Small symbolic checks of paths and charges in the one-step argument.
Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.

Uses a finite alphabet for supplementary tests of the direct proof.
Each code is (owner, addition, second hole). Negative symbols are
outside the owner alphabet. Charges are deliberately overestimated.
"""
from collections import Counter
from itertools import permutations, product

N = 9
A, B = 1, 2
owners = range(N)
tips = range(-2, N)
holes = [-3, *owners]
stats = Counter()


def valid(r):
    p, e, d = r
    return p in owners and e in tips and d in holes and len(set(r)) == 3


def options(p):
    for e, d in product(tips, holes):
        r = (p, e, d)
        if valid(r):
            yield r


def opponents(r):
    p, e, d = r
    if e in owners:
        yield A, (e, p, d)
    if d in owners:
        yield B, (d, e, p)


def touches(r, s):
    return any(s == z for _, z in opponents(r))


def alternatives(r):
    for x in options(r[0]):
        if (x[A] == r[A]) != (x[B] == r[B]):
            yield x


def requirements(i, j, k, alt, o):
    """Pattern name, required owner, required addition, required hole.
    A blank alternative at j permits all possible exceptional charges.
    """
    p, e, d = o
    if p in (i, j):
        return
    if (e, d) == (i, j):
        yield "K", None, None, None
    if (e, d) == (j, i):
        yield "L", None, None, None
    if d in (i, j) and e in owners and e not in (i, j):
        if p == k:
            yield "Q", e, i, None
        if p != k:
            yield "gain", e, k, i + j - d
        if e != k and d == j:
            yield "book", e, i, j
    if e == i and d in owners and d not in (i, j, k):
        yield "top", d, i, j
    if e == j and d in owners and d not in (i, j) and p != k:
        if alt is None or alt == (j, k, d):
            yield "exceptional", d, k, j


def fits(r, condition):
    _, m, e, d = condition
    return r[0] == m and r[1] == e and d in (None, r[2])


def charges(o, selection, i=0, j=1, alt=None):
    k = selection[i][1]
    for condition in requirements(i, j, k, alt, o):
        m = condition[1]
        if m is None:
            yield condition
            continue
        if m in selection:
            if fits(selection[m], condition):
                yield condition
        elif any(fits(r, condition) for r in options(m)):
            yield condition


def together(a, b, q):
    m = a[1]
    if m is None or m != b[1] or m <= q:
        return True
    return any(fits(r, a) and fits(r, b) for r in options(m))


def no_charge(p, initial, changed, all_pairs=False):
    own = list(charges(initial[p], initial, alt=changed[1]))
    assert not own, (initial, changed, p, own)
    stats["own exclusions"] += 1
    if all_pairs:
        for i, j in permutations(set(owners) - set(initial), 2):
            for k in set(tips) - {i, j}:
                sel = dict(initial)
                sel[i] = (i, k, j)
                sel[j] = (j, k, i)
                rest = list(charges(initial[p], sel, i, j))
                assert not rest, (initial, p, i, j, k, rest)
                stats["other exclusions"] += 1


def terminal(q, O, W):
    """Both ends are single. Only codes outside the path can change."""
    assert q in (2, 3)
    assert touches(W[q-1], W[q]) and W[q-1][2] == q
    k = O[0][1]
    stats["terminal %s" % q] += 1
    for p in range(1, q-1):
        assert W[p][1:] != (q, q-1)
    for p in range(q+1, N):
        for row in options(p):
            if row[2] not in owners:
                continue
            if any(touches(row, x) for x in O.values()):
                continue
            if any(touches(row, x) for x in W.values()):
                continue
            first = list(charges(row, O, alt=W[1]))
            last = list(charges(row, W, q, q-1, O[q-1]))
            if row[1:] == (q, q-1):
                assert not first, (O, W, row, first)
            stats["exterior rows"] += 1
            if q == 2 and k in owners and p != k:
                continue
            for a, b in product(first, last):
                if not together(a, b, q):
                    continue
                assert q == 2 and k not in owners, (O, W, row, a, b)
                assert ((a[0], b[0], row[1:]) in
                        {("exceptional", "L", (1, 2)),
                         ("L", "exceptional", (1, 0))})
                stats["exceptional intersections"] += 1


def extend(O, W, stop=0):
    """Try appending an opponent, and also test returns along the path.
    New owners along the path are numbered consecutively.
    """
    t = len(O)
    p = t-1
    for alt in alternatives(O[p]):
        if touches(alt, O[0]):
            continue
        assert not any(touches(alt, W[u]) for u in range(1, p)), (O, W, alt)
        for typ, row in opponents(alt):
            if row[0] != t or any(touches(row, x) for x in O.values()):
                continue
            if any(touches(row, W[u]) for u in range(p)):
                continue
            if stop and row[2] not in owners:
                continue
            initial = {**O, t: row}
            changed = {**W, p: alt, t: row}
            stats["extensions %s" % t] += 1
            if stop:
                no_charge(t, initial, changed)
                continue
            if t == 2:
                if typ == B:
                    no_charge(2, initial, changed, all_pairs=True)
                    for kind, r in opponents(alt):
                        if kind == A and r[0] not in initial:
                            no_charge(r[0], {**initial, r[0]: r}, changed, True)
                    terminal(2, initial, changed)
                    extend(initial, changed, stop=1)
                else:
                    if row[2] != 0:
                        no_charge(2, initial, changed, all_pairs=True)
                    extend(initial, changed)
            else:
                assert t == 3
                no_charge(3, initial, changed, all_pairs=True)
                if any(r[2] not in owners for r in initial.values()):
                    continue
                if typ == B:
                    terminal(3, initial, changed)
                extend(initial, changed, stop=1)


def rank_five():
    k = -1
    other = [(0, k, 1), (1, k, 0), (1, k, 2), (2, k, 1), (4, 1, 0)]
    for alt in alternatives((3, 1, 2)):
        if alt[2] not in range(5) or alt[1] >= 5:
            continue
        assert not any(touches(alt, r) for r in other)
        assert alt[1:] not in {(0, 1), (2, 1)}
        stats["rank five changes"] += 1
    T = frozenset(range(5))

    def row(code):
        p, e, d = code
        return (T - {p, d}) | {p+10, e+10}

    kept = [row(r) for r in other if r[0] != 2 and r[2] != 0] + [row((3, 1, 2)), row((4, 1, 0))]
    assert len(kept) == 4
    # w cannot coincide with the tips at 1, 2 or the new addition k.
    for w in (0, 3, 4, 5):
        S = (T - {1, 2, 3}) | {11}
        Uq = S | {12, 10+w}
        if any(len(Uq & r) >= 4 for r in kept):
            continue
        K = (T - {1, 2}) | {12, 10+w}
        for z in (2, w):
            Y = S | {2, 10+z}
            assert all(len(X - Z) >= 2 for X, Z in permutations([K, Y, T] + kept, 2))
            stats["rank five gains"] += 1
    assert stats["rank five gains"] > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so all assertions are checked")
    for tip in set(tips) - {0, 1}:
        initial = {0: (0, tip, 1), 1: (1, tip, 0)}
        extend(initial, initial)
    rank_five()
    for name in sorted(stats):
        print(name, stats[name])

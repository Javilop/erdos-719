"""Small direct checks of both repairs and of charges at a single pair.
Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.

All contacts are evaluated on actual sets, without using the
difference-list rule. Conditions on other representatives are relaxed
when this only enlarges the candidates for a blocking option.
"""
from collections import Counter
from itertools import product


def run(k):
    inside = frozenset(range(k))
    outside = frozenset(range(k, k+8))
    pts = inside | outside
    a, A, v = range(3)
    b, B, e, w, h = range(k, k+5)
    R = inside - {a, A}
    U = R | {b, A}
    P = R | {b, e}
    J = R | {a, B}
    X = R | {B, e}
    K = R | {b, w}
    tally = Counter()

    def touch(s, t):
        assert len(s) == len(t) == k
        return len(s & t) >= k-1

    def avoids(s, *rows):
        return all(not touch(s, t) for t in rows)

    def changes(s):
        for d, z in product(s, pts-s):
            yield d, z, (s-{d}) | {z}

    def owners(extra, omit=(), avoid=()):
        for x, y in product(R, outside-{b, B}):
            u = (inside-{x}) | {y}
            if not avoids(u, extra, P, X, *omit):
                continue
            for d, z, o in changes(u):
                if avoids(o, inside, U, J, P, X, extra, *avoid):
                    yield x, y, d, z, u, o

    for g in (B, h):
        S = (R-{v}) | {g}
        V = S | {b, w}
        Q = S | {b, e}
        L = S | {b, A}
        assert touch(P, Q) and avoids(K, Q, X, J)
        for x, y, d, z, u, o in owners(V, omit=(Q, K)):
            if touch(K, o):
                assert (y, z, d) == (w, b, A)
                tally["primary K"] += 1
            if g == B:
                reciprocal = S | {b, a}
                assert avoids(L, K, X, inside)
                assert avoids(reciprocal, K, X, inside)
                if touch(L, o):
                    assert (x, z, d) == (v, B, a)
                    tally["single L"] += 1
                if touch(reciprocal, o):
                    assert (x, z, d) == (v, b, A)
                    tally["single reverse"] += 1
                for r in outside-{b, B, e, w}:
                    Y = S | {b, r}
                    if touch(Y, o):
                        assert x == v and y == r
                        assert (z, d) in {(b, A), (B, a)}
                        assert len(u-V) == 3
                        tally["primary book"] += 1
                continue
            if not touch(Q, o):
                continue
            assert x == v and d in {a, A}
            assert y in {e, g} and z in {b, e, g}
            if y == g:
                assert touch(u, L)
            if y == e:
                assert len(u-V) == 3
            # With z=b, y=g violates privacy at V. With y=e,
            # privacy at U and avoidance of P are incompatible.
            assert z != b
            assert {y, z} == {e, g}
            first = (y == g)
            alpha = a if d == A else A
            assert o == S | {e, alpha}
            tally["first repair" if first else "second repair"] += 1
            Knew = R | {b, g}
            rest = list(owners(V, omit=(Q, K, u, o), avoid=(u, o)))

            def pair(F, Y, gain):
                assert avoids(F, Y, X, o, J, u, inside)
                assert avoids(Y, X, o, U, J, inside)
                for x1, y1, d1, z1, _, o1 in rest:
                    if touch(K, o1):
                        assert (y1, z1, d1) == (w, b, A)
                    if F != K and touch(F, o1):
                        assert not first and (y1, z1) == (g, b)
                        tally["exception to second K"] += 1
                    if not touch(Y, o1):
                        continue
                    if first:
                        assert gain and (y1, z1, d1) == (w, g, alpha)
                        tally["gain contact"] += 1
                    else:
                        assert (y1, z1) == (g, b)
                        tally["exception to second Y"] += 1

            for r, t, Y in changes(V):
                if not avoids(Y, o, U, J):
                    continue
                if touch(Y, u):
                    assert first
                    assert Y in [S | {d, f} for f in (b, w)]
                    tally["gain"] += 1
                    pair(K, Y, True)
                elif touch(Y, Q):
                    if r == w:
                        assert t in (outside-{g, b, w, e}) | {a}
                        assert t != a or (not first and alpha == A)
                    else:
                        assert t == e and r in (R-{v}) | {g}
                    if r != g:
                        pair(K, Y, False)
                        tally["surviving private"] += 1
                        continue
                    assert touch(Y, P) and touch(Y, K)
                    pair(Knew, Y, False)
                    tally["new K"] += 1
                    possibles = {W for _, _, W in changes(U)
                                 if touch(W, V) and avoids(W, Y, J, u)}
                    if first:
                        assert possibles == {Knew}
                    else:
                        assert possibles == {Knew, L}
                        Rextra = S | {e, w}
                        assert avoids(Rextra, K, L)
                        assert avoids(L, K, J, u)
                        assert avoids(Rextra, U, J, u)
                        for t2 in R-{v}:
                            assert not touch((V-{t2}) | {e}, o)
    assert len(tally) == 12 and min(tally.values()) > 0, tally
    print("rank", k)
    for name in sorted(tally):
        print(name, tally[name])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so all assertions are checked")
    for value in (5, 6, 8):
        run(value)

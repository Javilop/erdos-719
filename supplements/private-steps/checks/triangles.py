"""Finite controls for the rank-three arguments and the full triangle case.

The completion and orientation proofs are in paper.tex. All closure
checks here build triangles directly from pairs of the specified rows.
"""
from itertools import combinations

R = frozenset


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def rows(data):
    return tuple(map(R, data.split()))


def touch(x, y):
    return len(x & y) >= 2


def packing(F):
    return all(not touch(x, y) for x, y in combinations(F, 2))


def private(x, u, M):
    return x not in M and touch(x, u) and all(y == u or not touch(x, y) for y in M)


def augmented(F, M):
    return any(map(packing, combinations(F, len(M) + 1)))


def all_triples(points):
    return tuple(map(R, combinations(sorted(points), 3)))


def closure(F):
    pairs = {R(p) for x in F for p in combinations(x, 2)}
    return {t for t in all_triples(R().union(*F)) if all(t - {x} in pairs for x in t)}


def positive(F, M, depth=0):
    for u in M:
        ps = [x for x in F if private(x, u, M)]
        if not ps:
            return False
        if depth:
            for p in ps:
                if not positive(F, M - {u} | {p}, depth-1):
                    return False
    return True


def induced():
    U, V, X, Y = rows("abc ade abd ace")
    M = {U, V}
    N = {X, Y}
    pool = all_triples("abcdexy")
    changed = unchanged = forced = failures = 0
    # Each original private row introduces at most one new point.
    for p in pool:
        if not private(p, U, M):
            continue
        for q in pool:
            if not private(q, V, M):
                continue
            F = closure(M | N | {p, q})
            if augmented(F, M):
                continue
            changed += 1
            require(positive(F, N), "one of two new triangles is empty")
            for x in N:
                require(any(touch(r, x) and not touch(r, next(iter(N-{x}))) and
                            (private(r, U, M) or private(r, V, M))
                            for r in F), "missing original private touching a new row")
    # Any unchanged empty W must meet Y and use b or d, up to symmetry.
    # Choose the normal form W=bez and all allowed choices of an original
    # private row at U. Include the forced triangle bdz and close.
    W, Q = rows("bez bdz")
    Ws = [w for w in all_triples("abcdez") if packing(M | {w}) and
          w not in M and w & Y and w & R("bd")]
    require(set(Ws) == set(rows("bez cdz")), "unchanged representatives")
    A = M | {W}
    available = [r for r in all_triples("abcdezx") if private(r, W, A) and R("bd") < r]
    require(available == [Q], "unchanged private list")
    for p in all_triples("abcdezx"):
        if not private(p, U, A):
            continue
        unchanged += 1
        F = closure(A | N | {p, Q})
        if augmented(F, A):
            continue
        require(p == R("bcd"), "ordinary private survived")
        # No private row of W survives after the substitution. A gain in
        # this state must be a common neighbor of U and W.
        before = {p, V, W}
        for gain in all_triples("abcdez"):
            if not (touch(gain, U) and private(gain, W, before)):
                continue
            forced += 1
            require(gain == R("abz"), "unlisted gain")
            require(augmented(F | {gain}, A), "second direct gain")
            H = closure(F | {gain})
            require(augmented(H, A), "no augmentation after required gain")
            require(all(private(r, V, A) for r in rows("adz cde")), "opposite rows")
            failures += 1
    require(changed > 0 and unchanged > 0 and forced == failures == 1, "closure totals")
    print("Triangle closure", changed, "surviving first pairs,", unchanged,
          "unchanged-position alternatives,", forced, "forced gain")


def marked():
    # A family with q independent associations and an A request.
    A = rows("dez tey dtz tyd eyz")
    B = rows("abd aut abe aue adt bde etu")
    # Each side of the calculation can be repeated on fresh a,b,u.
    packs3 = [s for s in combinations(B, 3) if packing(s)]
    require(len(packs3) == 3 and not any(map(packing, combinations(B, 4))), "marked groups")
    require(all(R("adt") in s and {R("bde"), R("etu")} & set(s) for s in packs3),
            "large group misses common pairs")
    require(not any(map(packing, combinations(A, 3))), "A group")
    require(all(not packing(s + t) for s in packs3 for t in combinations(A, 2)),
            "joint augmentation")
    for q in (1, 2, 3, 5):
        M, P, F = list(A[:2]), list(A[2:4]), list(A)
        paid = set(rows("dz ty de et dt ez"))
        for j in range(q):
            def copy(x):
                return R(f"{u}{j}" if u in "abu" else u for u in x)
            block = list(map(copy, B))
            M.extend(block[:2])
            P.extend(block[2:4])
            F.extend(block)
            paid.update(map(copy, rows("ab au")))
        require(packing(M), "marked initial packing")
        require(all(private(p, u, M) for u, p in zip(M, P)), "marked privacy")
        require(all(sum(touch(p, u) for u in M) >= 2 for p in set(F)-set(M)-set(P)),
                "extra private")
        require(all(sum(touch(p, y) for y in P) == 2 for p in P), "components of order two")
        require(all(any(c < x for c in paid) for x in F), "marked cover")
        require(len(paid) == 2*len(M) - (2*q-2), "marked savings")
        reduced = paid - {R("dz"), R("ty")}
        require(all(any(c < x for c in reduced) for x in F), "alternate cover")
        require(len(reduced) == 2*q+4, "alternate cover cost")
        if q <= 2:
            require(not augmented(F, M), "small repeated association")
    # Two distinct active sides can really request the same t.
    M = set(rows("abd atu dez zvt"))
    F = M | set(rows("abe aue bez zvb abu ade adt bde bdz dtz evz"))
    require(not augmented(F, M) and positive(F, M, 2), "opposite requests")
    require(not packing(rows("bde adt dtz aue zvb")), "opposition control")
    print("Marked pairs 1 2 3 5 associations and equal-tip control passed")


def separation():
    F = set(rows("023 056 024 045 025 036"))
    M = set(rows("023 056"))
    N = set(rows("025 036"))
    require(not augmented(F, M), "six-row block packing")
    require(positive(F, M, 2) and not positive(F, M, 3), "step counts")
    require(packing(N) and not positive(F, N), "unreachable obstruction")
    require(closure(F)-F == {R("245")}, "missing triangle")
    require(augmented(closure(F), M), "induced control")
    print("Rank-three arbitrary-family separation and its missing triangle passed")


if __name__ == "__main__":
    induced()
    marked()
    separation()

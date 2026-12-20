"""One-step local tests. Python 3.8 or later. No third-party modules."""
from itertools import combinations, product
from collections import Counter

R = frozenset


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def rows(data):
    return tuple(map(R, data.split()))


def name(row):
    return "".join(sorted(row))


def show(rows):
    return " ".join(sorted(map(name, rows)))


def hit(a, b):
    return len(a & b) >= 2


def packing(F):
    return all(not hit(a, b) for a, b in combinations(F, 2))


def augmented(F, m):
    return any(packing(P) for P in combinations(F, m+1))


def owners(x, M):
    return R(i for i, u in enumerate(M) if hit(x, u))


def proper(M, L, given):
    if not packing(M) or len(M) != len(L):
        return False
    if not all(len(x) == 3 for x in set(M).union(*L, given)):
        return False
    if any(not choices or any(x in M or owners(x, M) != {i} for x in choices)
           for i, choices in enumerate(L)):
        return False
    if any(not hit(x, y) for choices in L for x, y in combinations(choices, 2)):
        return False
    return all(len(owners(x, M)) >= 2 for x in given)


def shared(M, i, j):
    a, b = M[i], M[j]
    c = a & b
    if not c:
        return set()
    return {c | {x, y} for x in a-c for y in b-c if owners(c | {x, y}, M) == {i, j}}


def clauses(M, L, both_rich=True):
    # A private row p at i removes the full private list at j.
    # A gain must have had exactly these two original owners.
    conditions = set()
    for i, source in enumerate(L):
        for p in source:
            for j, target in enumerate(L):
                if i == j or not all(hit(p, q) for q in target):
                    continue
                if not both_rich and min(len(source), len(target)) > 1:
                    continue
                choices = R(x for x in shared(M, i, j) if not hit(p, x))
                require(len(choices) <= 2, "large gain clause")
                conditions.add(choices)
    return sorted(conditions, key=lambda a: (len(a), show(a)))


def completions(M, L, given, both_rich=True):
    fixed = set(M).union(*L, given)
    conditions = [s for s in clauses(M, L, both_rich) if not s & fixed]
    for choice in product(*conditions):
        F = fixed.union(choice)
        if not augmented(F, len(M)):
            yield F


def placements(old, count, prefix=(), fresh=0):
    # All injections, identifying the fresh letters by first appearance.
    if not count:
        yield prefix
        return
    for p in sorted(old - set(prefix)):
        yield from placements(old, count-1, prefix+(p,), fresh)
    yield from placements(old, count-1, prefix+(str(fresh),), fresh+1)


def variable(a, b, d, e, t, u, w, kind):
    require(kind in ("V2", "V3"), "variable type")
    M = rows(f"{a}{b}{d} {a}{u}{t} {d}{t}{w}")
    ps = f"{d}{w}{e} {t}{w}{e}"
    if kind == "V3":
        ps += f" {d}{t}{e}"
    L = (rows(b+d+e), rows(u+t+e), rows(ps))
    return M, L, rows(a+d+t)


def book(d, b, e, v, a, f, z):
    M = rows(f"{d}{e}{v} {a}{b}{d} {a}{v}{z}")
    L = (rows(b+e+v), rows(a+b+e+" "+a+b+f), rows(a+f+z))
    return M, L, rows(d+a+v)


def source(kind):
    if kind == "S":
        return book(*"dbevafz"), "e"
    return variable(*"abdetuw", kind), "b"


def append(A, B):
    M, L, given = A
    for u, choices in zip(*B[:2]):
        if u in M:
            if set(L[M.index(u)]) != set(choices):
                return None
        else:
            M += (u,)
            L += (choices,)
    given += B[2]
    return (M, L, given) if proper(M, L, given) else None


def slots(A):
    M, L, given = A
    return R().union(*M, *[x for g in L for x in g], *given) - M[0] - L[0][0]


def neighbors(A, h):
    # The designated position has U=ahd and P=ahe, with active pair ad.
    M, L, given = A
    U, P = M[0], L[0][0]
    a, = U & P - {h}
    d, = U - P
    e, = P - U
    old = slots(A)
    for z, in placements(old, 1):
        yield "A", (rows(d+e+z), (rows(e+z+h),), ())
    for z, u in placements(old, 2):
        yield "B", (rows(a+u+z), (rows(a+u+e),), ())


def second(A, h, kind):
    M, L, given = A
    U, P = M[0], L[0][0]
    a, = U & P - {h}
    d, = U - P
    e, = P - U
    for t, u, w in placements(slots(A), 3):
        if kind == "S":
            B = book(d, e, h, a, t, u, w)
        else:
            B = variable(d, h, a, e, t, u, w, kind)
        require(B[0][0] == U and B[1][0] == (P,), "fixed position")
        yield B


def requests():
    kinds = ("S", "V2", "V3")
    for kind in kinds:
        A, h = source(kind)
        M, L, given = A
        require(proper(*A) and next(completions(*A), None), "invalid reference request")
        alt, = M[0] & L[0][0] - {h}
        for target in ("same", "other") + kinds:
            values = Counter()
            tests = (neighbors(A, h if target == "same" else alt)
                     if target in ("same", "other") else
                     (("second", B) for B in second(A, alt, target)))
            for typ, B in tests:
                values["trials"] += 1
                aug = append(A, B)
                if aug is None:
                    continue
                values["valid"] += 1
                success = next(completions(*aug), None)
                if success is not None:
                    values["ok"] += 1
                    require(target == "same" and typ == "B", "conflicting directions")
                elif target in kinds and next(completions(*aug, both_rich=False), None):
                    values["weaker"] += 1
            require(values["trials"] == (17 if target in ("same", "other") else 34),
                    "assignment count")
            if target == "same":
                require(values["ok"] > 0, "positive neighbor control")
            if kind == target == "V2":
                require(values["weaker"] == 2, "rich-pair control")
            print(kind, target, *(values[k] for k in ("trials", "valid", "ok", "weaker")))


def direct(F, M):
    # A separate, literal check at every reachable state, for the B table.
    if augmented(F, len(M)):
        return False
    layers = [M]
    for x in F-set(M):
        I = owners(x, M)
        if len(I) == 1:
            i, = I
            layers.append(M[:i]+(x,)+M[i+1:])
    for N in layers:
        for i in range(len(N)):
            if not any(owners(y, N) == {i} for y in F-set(N)):
                return False
    return True


def opposites():
    # Anchor U=abd, P=abe and its first neighbor V=aut, Q=aue.
    # The opposite B neighbor uses b, v and w.
    seen = 0
    template = (rows("abd aut"), (rows("abe"), rows("aue")), ())
    profiles = Counter()
    for v, w in placements(R("ut"), 2):
        A = append(template, (rows("b"+v+w), (rows("b"+v+"e"),), ()))
        if A is None:
            continue
        M, L, given = A
        seen += 1
        G = list(completions(*A))
        forced = set.intersection(*G) if G else set()
        # Check every subset of all possible further rows independently.
        links = set()
        for i, j in combinations(range(3), 2):
            c = M[i] & M[j]
            if c:
                links.update(c | {x,y} for x in M[i]-c for y in M[j]-c)
        F = set(M).union(*L)
        solutions = []
        for n in range(len(links)+1):
            for chosen in combinations(links, n):
                K = F.union(chosen)
                if direct(K, M):
                    solutions.append(K)
        require(bool(G) == bool(solutions), "opposite existence")
        if G:
            require(forced == set.intersection(*solutions), "opposite forced rows")
        if w == "t":
            kind, extra = "equal", "adt bdt"
        elif v == "u":
            kind, extra = "top", f"ab{w} bdu btu"
        elif {v,w}.isdisjoint("ut"):
            kind, extra = "path", f"ab{w} bd{v}"
        else:
            kind, extra = "excluded", ""
        if extra:
            require(G and set(rows(extra)) <= forced, "opposite table")
        else:
            require(not G, "unexpected opposite form")
        profiles[kind] += 1
        print("opposite", v+w, kind, len(solutions), *show(forced-F).split())
    require(seen == 5 and profiles == {"equal":1, "top":1, "path":1, "excluded":2},
            "opposite shapes")


if __name__ == "__main__":
    requests()
    opposites()

"""One step versus two steps, including the local tests. Python 3.8+."""
from collections import Counter
from itertools import combinations as choose, permutations, product


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def label(x):
    return "".join(sorted(x))


def display(M):
    return " ".join(sorted(map(label, M)))


def parse(s):
    return tuple(map(frozenset, s.split()))


def edge(x, y):
    classes = ("012", "34", "56")
    return frozenset((x, y)) == frozenset("12") or not any(
        x in c and y in c for c in classes)


def clique(t):
    return all(edge(x, y) for x, y in choose(t, 2))


universe = "0123456"
F = tuple(frozenset(t) for t in choose(universe, 3) if clique(t))
M = parse("135 146 236 245")


def hit(a, b):
    return len(a & b) > 1


def packing(N):
    return not any(hit(x, y) for x, y in choose(N, 2))


def private(F, N):
    L = [[] for _ in N]
    for x in F:
        if x not in N:
            touched = [i for i, t in enumerate(N) if hit(x, t)]
            if len(touched) == 1:
                L[touched[0]].append(x)
    return L


def follow(F, N):
    for i, P in enumerate(private(F, N)):
        for y in P:
            T = N[:i]+(y,)+N[i+1:]
            check(packing(T), "replacement")
            yield T


def distance(F, N):
    if not all(private(F, N)):
        return 0
    layer = list(follow(F, N))
    if not all(all(private(F, U)) for U in layer):
        return 1
    if not all(all(private(F, V)) for U in layer for V in follow(F, U)):
        return 2
    return 3


def triple(F, N):
    L = private(F, N)
    for I in choose(range(len(N)), 3):
        if not any(len(L[i]) == 1 for i in I):
            continue
        if sum(any(hit(a, b) for a, b in product(L[i], L[j]))
               for i, j in choose(I, 2)) < 2:
            continue
        K = [x for x in F if not any(hit(x, N[i]) for i in range(len(N)) if i not in I)]
        U = tuple(N[i] for i in I)
        check(private(K, U) == [L[i] for i in I], "restriction of private lists")
        yield K, U


def local(F, N):
    if not all(private(F, N)):
        return 0
    return min((distance(K, U) for K, U in triple(F, N)), default=3)


def orbit(N):
    copies = set()
    for a, b, c in product(*map(permutations, ("12", "34", "56"))):
        for d, e in ((b, c), (c, b)):
            pi = dict(zip(universe, ("0",)+a+d+e))
            def move(N):
                return tuple(sorted((frozenset(pi[x] for x in t) for t in N), key=label))
            check(move(F) == F, "symmetry")
            copies.add(move(N))
    return copies


def certificate(N, cert):
    if isinstance(cert, str):
        check(not private(F, N)[N.index(frozenset(cert))], "empty")
        return
    I, steps, empty = cert
    U = parse(I)
    K, = [K for K, Y in triple(F, N) if U == Y]
    paths = parse(steps)
    check(len(paths) in (2, 4), "number of replacements")
    for p, q in zip(paths[::2], paths[1::2]):
        i = U.index(p)
        check(q in private(K, U)[i], "missing step")
        U = U[:i]+(q,)+U[i+1:]
    check(not private(K, U)[U.index(frozenset(empty))], "final empty")


def test():
    print("triangles", display(F))
    check(F == parse("035 036 045 046 123 124 125 126 135 136 145 146 235 236 245 246"),
          "triangle set")
    check(not any(packing(N) for N in choose(F, 5)), "packing of size five")
    pairs = [frozenset(p) for p in choose(universe, 2) if edge(*p)]
    def cover(D):
        return all(any(p <= t for p in D) for t in F)
    check(cover(parse("12 35 36 45 46")), "pair cover")
    check(not any(cover(C) for C in choose(pairs, 4)), "smaller cover")
    states = {N for N in choose(F, 4) if packing(N)}
    check(len(states) == 50 and M in states, "maximum packings")
    weights = Counter((distance(F, N), local(F, N)) for N in states)
    print("first failure, global/local", *sorted(weights.items()))
    check(weights == {(0, 0): 36, (1, 1): 12, (2, 2): 2}, "failure profile")
    check(distance(F, M) == 2, "witness")
    for N in sorted(follow(F, M), key=display):
        print("first step", display(N), *(len(P) for P in private(F, N)))
    reps = [
        ("035 046 123 145", 16, "035"),
        ("035 046 136 145", 4, ("035 046 136", "136 123", "035")),
        ("035 046 136 245", 4, "035"),
        ("035 123 145 246", 16, "145"),
        ("035 136 145 246", 8, ("035 136 145", "136 123", "145")),
        ("135 146 236 245", 2, ("135 146 236", "236 036 135 123", "146")),
    ]
    for s, n, cert in reps:
        N = parse(s)
        copies = orbit(N)
        check(len(copies) == n and copies <= states, "orbit")
        states -= copies
        certificate(N, cert)
        print("representative", s, n, local(F, N))
    check(not states, "all representatives")


if __name__ == "__main__":
    test()

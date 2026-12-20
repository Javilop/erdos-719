"""The nine-edge block and complete simplex families in the separation."""
from collections import Counter
from itertools import combinations as choose


def require(test, name):
    if not test:
        raise ArithmeticError(name)


edges = tuple(map(frozenset, "12 34 56 01 03 05 24 26 46".split()))


def lists(M):
    return tuple(tuple(i for i, x in enumerate(edges) if i not in M
                       and [j for j in M if edges[j]&x] == [u]) for u in M)


def steps(M):
    for j, L in enumerate(lists(M)):
        for t in L:
            yield M[:j]+(t,)+M[j+1:]


def level(M):
    if not all(lists(M)):
        return 0
    if not all(all(lists(N)) for N in steps(M)):
        return 1
    if not all(all(lists(R)) for N in steps(M) for R in steps(N)):
        return 2
    return 3


def block():
    packings = [M for M in choose(range(9), 3) if len(set().union(*(edges[i]for i in M)))==6]
    require(len(packings)==10, "block packings")
    for M in packings:
        if all(lists(M)):
            require(6 not in M, "positive matching with 24")
            require(all(len(s)==1 for s in lists(M)), "positive lists")
            P = [edges[s[0]] for s in lists(M)]
            require(all(x & y for x,y in choose(P,2)), "private contacts")
    counts = Counter(map(level, packings))
    require(counts=={0:6, 1:3, 2:1}, "distances")
    require(level((0,1,2))==2, "one-step witness")
    for D in choose("0123456",3):
        require(not all(set(D)&x for i,x in enumerate(edges) if i!=6), "small cover")
    print("Block: 10 maximum matchings, first failure counts", *sorted(counts.items()))


def family(r):
    H = frozenset(range(r-1))
    def point(h, name):
        return r+int(name) if name in "24" else r+9+7*h+int(name)
    F = tuple(H-{h} | {point(h,z) for z in edge} for h in sorted(H) for edge in edges)
    require(len(set(F))==9*(r-1) and not frozenset.intersection(*F), "rows and support")
    for i, j in choose(range(len(F)),2):
        hit = len(F[i]&F[j])>=r-1
        expected = bool(edges[i%9]&edges[j%9]) if i//9==j//9 else i%9==j%9==6
        require(hit==expected, "cross-block contacts")
    def faces(t):
        return {t-{p} for p in t}
    shadow = set().union(*(faces(t) for t in F))
    cliques = {x|y for x,y in choose(shadow,2) if len(x|y)==r and faces(x|y)<=shadow}
    require(cliques==set(F), "shadow closure")
    cover = {H-{h} | {point(h,z)} for h in H for z in "0246"}
    require(len(cover)==4*(r-1) and all(faces(t)&cover for t in F), "cover")
    print("Separation rank",r,"rows",len(F),"packing",3*(r-1),"cover",len(cover))


if __name__ == "__main__":
    block()
    for r in range(4,11):
        family(r)

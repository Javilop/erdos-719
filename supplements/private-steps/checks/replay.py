"""Independent check by a graph of packings, for local problems on up to three positions.

In each test we begin with a list of mandatory members, including the original
maximum packing in positions 0 through h-1. Further members can only be common
neighbors of at least two of the original members. Generate them in the union
of the original members, without using any of the lists in the text.
"""
from functools import lru_cache
from itertools import combinations as choose, permutations, product, chain
from collections import Counter

R = frozenset


def require(good, claim):
    if not good:
        raise ArithmeticError(claim)


def hits(x,y):
    return len(x-y) < 2


def bits(mask):
    while mask:
        value = mask & -mask
        yield value.bit_length()-1
        mask ^= value


def bmask(S):
    return sum(1 << x for x in S)


def graph(rows):
    return tuple(bmask(j for j,y in enumerate(rows) if not hits(x,y)) for x in rows)


def cliques(G, size, allowed):
    if size == 0:
        yield 0
        return
    for i in bits(allowed):
        allowed ^= 1 << i
        for others in cliques(G, size-1, allowed & G[i]):
            yield (1 << i) | others


def step_table(G,h):
    all_rows = (1 << len(G))-1
    oversized = tuple(cliques(G,h+1,all_rows))
    packings = tuple(cliques(G,h,all_rows))
    extensions = {}
    for p in packings:
        for i in bits(p):
            extensions.setdefault(p ^ (1 << i),set()).add(p)
    pairs = {p:tuple(extensions[p ^ (1 << i)]-{p} for i in bits(p)) for p in packings}

    def accepted(pool):
        if any(not (p & ~pool) for p in oversized):
            return False
        reached, todo = set(),{(1 << h)-1}
        for depth in range(3):
            add = set()
            for p in todo:
                for moves in pairs[p]:
                    left = {q for q in moves if not (q & ~pool)}
                    if not left:
                        return False
                    if depth < 2:
                        add.update(left)
            reached.update(todo)
            todo = add - reached
        return True
    return accepted


@lru_cache(maxsize=16384)
def common_part(G,h,start):
    """Intersection of all passing completions of the given labeled graph."""
    feasible = step_table(G,h)
    result = -1
    for t in range(1 << (len(G)-start)):
        pool = ((t+1) << start) - 1
        if feasible(pool):
            result &= t
    return result


@lru_cache(maxsize=16384)
def common_neighbors(x,y):
    # For avoiding x and y, every common neighbor lies in their union.
    pool = (R(z) for z in choose(sorted(x|y),len(x)))
    return R(t for t in pool if hits(t,x) and hits(t,y))


def possible(M):
    return R().union(*(common_neighbors(x,y) for x,y in choose(M,2)))


def cluster(M,L,known):
    h = len(M)
    if any(hits(x,y) for x,y in choose(M,2)):
        return None
    if any([j for j,y in enumerate(M) if hits(p,y)] != [i] or p == M[i]
           for i,P in enumerate(L) for p in P):
        return None
    cross = {(i,j) for i,j in choose(range(h),2)
             if any(hits(p,q) for p,q in product(L[i],L[j]))}
    base = R(M).union(*L)
    pool = set(known)
    shared = possible(M)
    require(pool <= shared,"request not shared")
    for t in range(1 << h):
        I = list(bits(t))
        if len(I) not in (2,3) or min(len(L[i]) for i in I) != 1:
            continue
        if sum(z in cross for z in choose(I,2)) < len(I)-1:
            continue
        reps = tuple(M[i] for i in I)
        included = [M[j] for j in range(h) if j not in I]
        more = {x for x in shared if all(not hits(x,z) for z in included)}
        yes = reps + tuple(chain.from_iterable(L[i] for i in I)) + tuple(more & pool)
        extra = tuple(more - pool)
        forced = common_part(graph(yes+extra),len(I),len(yes))
        if forced == -1:
            return None
        pool.update(extra[i] for i in bits(forced))
    G = graph(tuple(base | pool))
    return next(cliques(G,h+1,(1<<len(G))-1),None) is not None


def request(H,e,v,a,f,p=None,z=None):
    """The designated position and its private row are H+d, H+b."""
    d,b = -1,-2
    S = H - {e,v}
    V = S | {a,b,d}
    J = H | {d}
    T = S | {a,d,v}
    if p is None:
        K = (T-{d}) | {z}
        B = S | {a,b,f}
        PK = (K-{v}) | {f}
    else:
        K = (T-{p}) | {f}
        B = (V-{p}) | {e}
        PK = (K-{v}) | {e}
    return (V,J,K),((S | {a,b,e},B),(H | {b},),(PK,)),T


def neighbors(D,H,E):
    M,L,T = D
    J = M[1]
    P = L[1][0]
    # Choose the representative first, then all common neighbors with P.
    over = R().union(*M,*chain.from_iterable(L),{100,101})
    total = Counter()
    for removed,added in product(choose(J,2),choose(over-J,2)):
        U = (J-set(removed)) | set(added)
        if len(P-U) > 2:
            continue
        for r,x in product(U,over-U):
            Q = (U-{r}) | {x}
            if Q==U or Q==P or not hits(U,Q) or not hits(P,Q):
                continue
            total["trials"] += 1
            if hits(T,U):
                continue
            result = cluster(M+(U,), L+((Q,),), {T})
            if result is None:
                continue
            total["local"] += 1
            if result:
                total["augment"] += 1
                continue
            requests = [r for r in possible((J,U)) if not hits(P,r) and not hits(Q,r)]
            require(len(requests)==1,"no unique request")
            if J-requests[0]=={0}:
                require(Q-U=={-2},"coincident direction has wrong type")
                total["same"] += 1
            else:
                require(E=='T' and J-U <= H-{0,1,2} and U-J=={-2,10},"extra direction")
                total["other"] += 1
    return tuple(total[x] for x in ("trials","local","augment","same","other"))


def both(D,H,D2):
    M,L,T = D
    over = R().union(*M,*chain.from_iterable(L),{100,101,102}) - H - {-2,-1}
    totals = [0,0,0]
    for e,v in permutations(H,2):
        if e==0:
            continue
        for a,f in permutations(over,2):
            for value in (H-{e,v} if D2=="T" else over-{a,f}):
                N,A,T2 = request(H,e,v,a,f,**({"p":value} if D2=="T" else {"z":value}))
                totals[0] += 1
                merged = dict(zip(M+N,L+A))
                if any(set(merged[u])!=set(B) for u,B in zip(M+N,L+A)):
                    continue
                if any(hits(T,u) for u in set(N)-set(M)) or any(hits(T2,u) for u in set(M)-set(N)):
                    continue
                result = cluster(tuple(merged),tuple(merged.values()),{T,T2})
                if result is not None:
                    totals[1] += 1
                    require(result,"different directions survived")
                    totals[2] += 1
    return tuple(totals)


def verify():
    for k,target in enumerate(((504,12,4,8,0,920,3,3),(780,29,21,8,0,2520,431,431),
                               (1110,62,52,8,2,5280,1593,1593),(0,0,0,0,0,9500,3759,3759)),4):
        H=R(range(k-1))
        tally=[0]*8
        for kind in ("T","B"):
            D=request(H,0,1,10,11,**({"p":2} if kind=="T" else {"z":12}))
            if k<=6:
                q=neighbors(D,H,kind)
                for i,v in enumerate(q): tally[i]+=v
                print("neighbor",k,kind,*q)
            for s in ("T","B"):
                q=both(D,H,s)
                for i,v in enumerate(q): tally[i+5]+=v
                print("two",k,kind+s,*q)
        print(k,"total",*tally,flush=True)
        require(tuple(tally)==target,"incorrect direction counts")
    print("All direction checks passed.")


if __name__=="__main__":
    verify()

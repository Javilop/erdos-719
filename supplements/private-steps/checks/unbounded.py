"""Reconstruct the simplex family, count the local exchanges and check the cost comparison."""
from collections import defaultdict
from itertools import combinations as choose
from math import comb

PAIRS = ("23", "56", "24", "45", "25", "36")


def check(ok, claim):
    if not ok:
        raise ArithmeticError(claim)


def internal():
    """Local upper bounds allow every replacement not blocked within this group."""
    graph = list(map(frozenset, PAIRS))
    matchings = [t for t in choose(range(6),2) if not graph[t[0]] & graph[t[1]]]
    squares = set()
    exceptional = set()
    for M in matchings:
        available = {j:sum(j != i and bool(x & graph[j]) and not (x & graph[l])
                           for i,x in enumerate(graph)) for j,l in (M,M[::-1])}
        options = [N for N in matchings if all(graph[i]&graph[j] for i in M for j in N)]
        if options:
            squares.add(M)
        exceptional.update(j for j in M if available[j] + bool(options) > 2)
        check(max(available[j] + bool(options) for j in M if j != 4) <= 2, "too many local exchanges")
        check(min(available[j] for j in M if j != 4) <= 1, "an inexpensive pair")
    check(exceptional=={4}, "the nonchord restriction is necessary")
    check(squares=={(0,1),(4,5)}, "square classification")
    print("Matchings and states with squares",len(matchings),len(squares))


def family(k,q,L,reach=False):
    r=k-2
    cores=list(map(frozenset,choose(range(q),r)))
    C=len(cores)
    A0=cores.pop()
    family, initial, chords, cover = [], [], set(), set()
    owners = defaultdict(list)
    for i,A in enumerate(cores):
        points={"2":q,"5":q+1}
        points.update({letter:q+2+i*3+j for j,letter in enumerate("346")})
        for j,pair in enumerate(PAIRS):
            if j<2:
                initial.append(len(family))
            if j==4:
                chords.add(len(family))
            family.append(A | {points[x] for x in pair})
        cover.update(A|{points[x]} for x in "235")
    last=len(family)
    initial.append(last+1)
    chords.add(last)
    family.append(A0|{q,q+1})
    family.extend(A0|{q,q+3*C+j} for j in range(L))
    cover.add(A0|{q})
    n=len(family)
    check(n==6*(C-1)+L+1==len(set(family)), "family size")
    check(len(initial)==2*C-1 and len(cover)==3*C-2, "bounds")
    check(not frozenset.intersection(*family), "common point")
    for j,x in enumerate(family):
        for v in x:
            owners[x-{v}].append(j)
    # Every candidate simplex must be the union of two faces with a common ridge.
    ridge=defaultdict(set)
    for y in owners:
        for v in y:
            ridge[y-{v}].add(v)
    candidates={B|{u,v} for B,tips in ridge.items() for u,v in choose(tips,2)}
    found={x for x in candidates if all(x-{v} in owners for v in x)}
    check(found==set(family), "additional simplex")
    check(all(any(x-{v} in cover for v in x) for x in family), "uncovered row")
    check(any(not(A&A0) for A in cores), "no distant group")
    G=[set() for _ in family]
    for y,ids in owners.items():
        nonchords = [j for j in ids if j<last and j not in chords]
        check(len(nonchords)<=2, "capacity for cycle rows")
        if nonchords:
            check(all(j<last for j in ids), "book touches a cycle row")
        for a,b in choose(ids,2):
            if min(a//6,C-1)!=min(b//6,C-1):
                check({a,b}<=chords, "external contact")
            G[a].add(b)
            G[b].add(a)
    for a,b in choose(sorted(chords),2):
        check((b in G[a])==(len(family[a]&family[b])==k-1),"chord contacts")
    seen=set()
    todo={0}
    while todo:
        a=todo.pop()
        seen.add(a)
        todo.update(G[a]-seen)
    check(len(seen)==n, "disconnected")
    check(not any(b in G[a] for a,b in choose(initial,2)), "initial packing")
    print("Rank",k,"core points",q,"rows",n,"faces",len(owners),"packing",len(initial),"cover",len(cover))
    if reach:
        masks=[sum(1<<j for j in near) for near in G]
        start=sum(1<<j for j in initial)
        old=set()
        todo={start}
        for depth in range(3):
            new=set()
            for M in todo:
                available=set()
                for j,mask in enumerate(masks):
                    if M>>j&1:
                        continue
                    u=M & mask
                    if u and not (u & (u-1)):
                        available.add(u)
                        if depth<2:
                            new.add(M ^ u ^ (1<<j))
                check(sum(available)==M,"missing replacement")
            print("Depth",depth,"new positive packings",len(todo))
            old.update(todo)
            todo=new-old


def bounds():
    count=0
    for k in range(4,105):
        for q in range(3*k,3*k+251):
            r=k-2
            C=comb(q,r)
            check(C*r==(q-r+1)*comb(q,r-1), "count of cores")
            check(C-1-r>comb(q,r-1), "square test excess")
            count+=1
    print("Cost comparisons",count)


if __name__=="__main__":
    internal()
    family(4,5,3,True)
    family(4,12,4,True)
    family(5,9,10)
    family(6,9,3)
    family(7,10,2)
    bounds()

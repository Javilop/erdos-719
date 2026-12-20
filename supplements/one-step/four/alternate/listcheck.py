"""Cross-check of the selection table by unrestricted new names.
This file is intentionally independent of the normalized representative
order. It compares all external labels then quotients by their action."""
from itertools import combinations as choose, permutations,product
from functools import lru_cache
import sys
if not __debug__:raise SystemExit('enable assertions')
def touch(a,b):
    return (a&b).bit_count()>=3
def points(a):
    while a:
        yield a&-a
        a &= a-1
def avoid(x,M):
    return all(not touch(x,y)for y in M)
def hit(x,M):
    return [i for i,y in enumerate(M) if touch(x,y)]
def all_four(n):
    return [sum(c) for c in choose([1<<i for i in range(n)],4)]
def canonical(M,L,s):
    m=len(M)
    def variants():
        for A,B in product(permutations(range(s)),permutations(range(s,m))):
            for P in product(*(permutations(L[i])for i in A+B)):
                rf=[15]+[M[i]for i in A+B]+sum((list(x) for x in P),[])
                r=0
                for a in rf:r|=a
                yield tuple(sorted(sum(1<<l for l,x in enumerate(rf) if x&p)for p in points(r)))
    return min(variants())
def actual(M,L,F):
    # For every private change at every position, test whether another
    # original single has become empty. Restrict to tested pairs.
    m,s=len(M),sum(len(P)==1 for P in L)
    full=set(M)|{15}|set().union(*L)
    E={(i,j)for i,j in permutations(range(m),2) if any(touch(a,b) for a,b in product(L[i],L[j]))}
    for i in range(m):
        for j in range(s):
            if (i,j)not in E:continue
            if not any((i,k)in E or (j,k)in E for k in set(range(m))-{i,j}):continue
            for q in L[i]:
                post=M[:i]+(q,)+M[i+1:]
                if hit(L[j][0],post)==[j]:continue
                gains=[f for f in F if hit(f,M)==sorted([i,j])and hit(f,post)==[j]]
                assert len(gains)<=1
                if not gains:return False
                full.add(gains[0])
    return not any(all(not touch(u,v)for u,v in choose(P,2))for P in choose(full,m+1))
def tally(m,s,mode):
    T=15
    M=tuple(15^(1<<i)^(1<<(4+i))for i in range(m))
    n=2*m-s
    # Enumerate unordered private lists over all fresh names.
    full=all_four(4+m+n)
    lists=[]
    for i in range(m):
        choices=tuple(p for p in full if not touch(p,T)and hit(p,M)==[i])
        if i<s:lists.append([(p,) for p in choices])
        else:lists.append([(p,q)for p,q in choose(choices,2)if touch(p,q)])
    count=0;good=0;seen=set()
    # A blocked pair of lists fails exactly when each of its allowed
    # choices touches each choice of the other (including empty products).
    for fixed in product(*lists[:s]):
        pick=[x[0]for x in fixed]
        avail=[[(L,[q for q in L if avoid(q,pick)])for L in R]for R in lists[s:]]
        for rich in product(*avail):
            if len(rich)==1:
                if rich[0][1]:continue
            else:
                if any(not touch(a,b)for a,b in product(rich[0][1],rich[1][1])):continue
            count+=1
            L=fixed+tuple(L for L,P in rich)
            # Unique identification by incidence vectors of canonical orbits.
            key=canonical(M,L,s)
            if key in seen:continue
            seen.add(key)
            good += actual(M,L,all_four(4+m))
    print(m,s,'raw failures',count,'orbits',len(seen),'accepted',good,flush=True)
    assert (len(seen),good)==mode
for v in [(3,2,(4,4)),(4,3,(45,45)),(4,2,(114,103))]:tally(*v)

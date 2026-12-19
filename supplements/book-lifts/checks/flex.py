"""Finite audit of the two-centre argument. Only the Python standard library is needed."""
from itertools import combinations, product

U=frozenset((0,1,2,3))
X=frozenset((0,1,2,4))
Y=frozenset((0,1,3,5))
def touch(a,b):
    return len(a&b)>=3

def blocks(A,B,m=2):
    possible=[(A-{i})|{j} for i in sorted(A&U) for j in sorted((B-U)|set(range(6,6+2*m)))]
    for k in range(m+1):
        for fam in combinations(possible,k):
            if all(not touch(u,v) for u,v in combinations(fam,2)):
                yield frozenset(fam)

def profiles(m=2):
    seen=set()
    for P,R in product(blocks(X,Y,m),blocks(Y,X,m)):
        M=P|R
        if not all(not touch(u,v) for u,v in combinations(M,2)):continue
        if any((v in P)!=touch(v,X) or (v in R)!=touch(v,Y) for v in M):continue
        # Canonicalize the at most twice m outside labels, preserving the main six.
        order=sorted(M,key=lambda v:(v not in P, tuple(sorted(v&U))))
        labels={}
        def norm(i):
            return i if i<6 else labels.setdefault(i,len(labels)+6)
        key=tuple(tuple(sorted(map(norm,sorted(v)))) for v in order)
        if key in seen:continue
        seen.add(key)
        yield P,R,tuple(order)

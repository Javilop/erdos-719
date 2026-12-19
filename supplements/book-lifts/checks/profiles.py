"""Independent finite tests for the proof of Sections 2.1 and 2.2."""
from itertools import product,combinations

def check(ok,details):
    if not ok:
        raise ValueError(details)

def tips(k, i=0, prefix=(), fresh=None):
    if i==k:
        yield prefix
        return
    if fresh is None:
        fresh=4+k
    for p in range(4,fresh+1):
        if p!=4+i:
            yield from tips(k,i+1,prefix+(p,),fresh+(p==fresh))

def test(k):
    T=frozenset(range(4))
    U=[(T-{i})|{4+i} for i in range(k)]
    kept=tested=exceptional=0
    for d in product(*(sorted(T-{i}) for i in range(k))):
        for y in tips(k):
            X=[(U[i]-{d[i]})|{y[i]} for i in range(k)]
            if any(len(x & z)>=3 for x,z in combinations(X,2)):
                continue
            if any(len(x & U[j])>=3 for i,x in enumerate(X) for j in range(k) if j!=i):
                continue
            kept+=1
            W=T.union(*X)
            delta=12-len(W)
            S=X+[T]
            free=[R-{v} for R in S for v in R if not any((R-{v})<=u for u in U)]
            check(len(free)==4+2*k and delta>=0,(X,'free'))
            for v in W:
                count=sum(v in f for f in free)
                check(count<=6+2*delta,(X,v))
            for a in range(2,4):
                for sub in combinations(W,a):
                    tested+=1
                    A=set(sub)
                    f=sum(not A.isdisjoint(F) for F in free)
                    b=sum(len(A&u)>=2 for u in U)
                    check(f-b<=5+2*a+2*delta,(X,A,f,b))
                    if a!=2 or f-2*b<=7+2*delta:
                        continue
                    occur=sum(A<=R for R in S)
                    if occur:
                        check((delta,b,f,occur)==(1,0,10,1),(X,A,f,b))
                        exceptional+=1
    print('owners',k,'profiles',kept,'pair and triple tests',tested,'exceptions',exceptional)
    return exceptional
if __name__=='__main__':
    check(sum(test(k) for k in range(2,5))>0,'exception never exercised')

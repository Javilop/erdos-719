"""Cross tests for two simultaneous alternatives, including pairs with an auxiliary on the other side."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
from itertools import combinations as choose
from collections import Counter

def assignments(variables,sofar=(),m=4):
    if not variables:
        yield sofar
        return
    var=variables[0]
    if var<4:
        yield from assignments(variables[1:],sofar+(var,),m)
        return
    for v in range(m+1):
        yield from assignments(variables[1:],sofar+(v,),max(m,v+1))

def scenarios(k):
    T=frozenset(range(k))
    records=[]
    def z(i):return k+i
    def touch(x,y):return len(x&y)>=k-1
    def independent(S):return all(not touch(x,y)for x,y in choose(S,2))
    def separate(A,B):return all(not touch(x,y) for x in A for y in B)
    def unit(a,r): # center a, other owner a+1
        R=T-{a,a+1}
        b,u=z(a),z(a+1)
        U=T-{a}|{b}
        V=T-{a+1}|{u}
        def choices(top,e,v,w):
            if len({b,u,e,w})<4 or v in {b,e,w} or top!=(v==u):return None
            W=R-{r}|{b,v,w}
            P=R|{b,e};Q=R|{u,e}
            Z=R-{r}|{b,v,e}
            D=R|{b,w}
            C=R-{r}|{b,v,a+1}
            L=R-{r}|{b,v,a} if top else Z
            return (U,V,W),(P,Q,Z,D,C,L),((Q,D,L),(Q,D,C))
        return choices
    counts=Counter()
    for t1,t2 in ((1,1),(0,1),(0,0)):
        for a,b in [(2,0),(2,1),(3,0),(3,1)]+([(4,0),(4,1),(2,4),(3,4),(4,4),(4,5)] if k>=6 else []):
            f=unit(0,a)
            g=unit(2,b)
            for values in assignments([5,1 if t1 else 5,5,5,3 if t2 else 5,5]):
                e,v,w,E,V,W=map(z,values)
                if a in {2,3} and b in {0,1} and (E==z(0) or e==z(2)):continue
                F=f(t1,e,v,w);G=g(t2,E,V,W)
                if F is None or G is None:continue
                if not independent(F[0]+G[0]):continue
                if not separate(F[1],G[0]) or not separate(G[1],F[0]):continue
                if not separate(F[1][:2],G[1][:2]):continue
                P,Q=F[2],G[2]
                reciprocal=a in {2,3} and b in {0,1}
                if not reciprocal:
                    assert all(separate(x,y) for x in P[:1+t1] for y in Q[:1+t2])
                    counts['opposed']+=1
                elif t1:
                    assert all(separate(x,y) for x in P for y in Q)
                    counts['top-top']+=1
                elif t2:
                    assert any(separate(P[0],y) for y in Q)
                    counts['path-top']+=1
                elif separate(P[0],Q[0]):
                    counts['path-path']+=1
                else:
                    counts['path-path collision']+=1
                    assert touch(P[0][2],Q[0][2])
                    assert {z(0),v,e}=={z(2),V,E}
                    # A further free owner could stop our use of the backup in
                    # the first path only if its outside pair is (v,z(0)).
                    assert v==z(2) and V==z(0) and a==3 and b==1
                    assert separate(P[1],Q[0])
    print(k,dict(counts))
if __name__=='__main__':
    scenarios(4)
    scenarios(6)

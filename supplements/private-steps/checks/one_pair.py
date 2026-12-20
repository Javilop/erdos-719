"""One-pair tests for the higher-rank positive-switch argument."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
from itertools import combinations as choose
from collections import Counter

def cases(k,kind,verbose=False):
    T=frozenset(range(k))
    t,d,r,f=range(4)
    h=r
    b,u,e,w,v=range(k,k+5)
    if kind=='top':v=u
    R=T-{t,d}
    U=R|{b,d};V=R|{u,t}
    P=R|{b,e};Q=R|{u,e}
    if kind=='mixed':
        W=T-{h,f}|{b,e}
        Z=T-{h,d}|{b,e}
        slots=T-{t,f}|{b,e},T-{h}|{b}
        packs=[(Q,Z,slots[0])]
    else:
        W=R-{r}|{b,v,w}
        Z=R-{r}|{b,v,e}
        D=R|{b,w}
        C=R-{r}|{b,v,d}
        A=R-{r}|{b,v,t} if kind=='top' else Z
        slots=D,C,A
        packs=[(Q,D,A),(Q,D,C)]
    def touch(x,y):return len(x&y)>=k-1
    def avoid(x,A):return all(not touch(x,y) for y in A)
    def ind(A):return all(not touch(x,y) for x,y in choose(A,2))
    assert ind((U,V,W))
    assert all(ind(A+(T,)) for A in packs)
    assert all(len(x)==k for x in (U,V,W,P,Q,Z,T)+slots)
    near=(U,V,W,P,Q,Z)+slots
    colors=sorted(set().union(*near)-T)
    ext1=max(colors)+1
    ext2=ext1+1
    tests=Counter()
    for a in sorted(R):
        for x in colors+[ext1]:
            if x in {b,u}:continue
            Y=T-{a}|{x}
            if not avoid(Y,near):continue
            for z in sorted(T-{a}):
                for g in colors+[ext1]+([ext2] if x==ext1 else []):
                    if g==x:continue
                    L=T-{a,z}|{x,g}
                    if not avoid(L,(U,V,W,P,Q,T)):continue
                    if touch(L,Z) and len(W&Y)!=k-2:continue
                    danger=tuple(not avoid(L,zs)for zs in packs)
                    tests[danger]+=1
                    if kind=='mixed':
                        assert not any(danger) or (a,z,g)==(f,t,e), (a,x,z,g)
                    else:
                        flagged=(x,z,g)==(w,d,b) and a!=r
                        if kind=='path':
                            assert not danger[0] or flagged, (a,x,z,g)
                            if a!=r and danger[1] and not flagged:
                                assert x==v and g==b,(a,x,z,g)
                        else:
                            if not flagged:
                                assert not danger[0] or (a,z)==(r,d)
                                assert not danger[1] or (a,z)==(r,t)
    if verbose:print(k,kind,dict(tests))
    return sum(tests.values())
if __name__=='__main__':
    total=sum(cases(k,x,k in (4,5,8))for k in range(4,17)for x in ('mixed','top','path'))
    print('cases',total)

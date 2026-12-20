"""Direct coordinate checks for the reciprocal auxiliary."""
from itertools import product


def run(k):
    T=frozenset(range(k))
    E=frozenset(range(k,k+7))
    a,A,v=range(3)
    b,B,e,w=range(k,k+4)
    R=T-{a,A}
    H=R|{b}
    U=H|{A}
    P=H|{e}
    J=R|{a,B}
    X=R|{B,e}
    RX=(J-{v})|{e}
    V=(R-{v})|{b,B,w}
    Y=(V-{w})|{e}
    RY=(V-{b})|{e}
    K=H|{w}
    G=H|{a}

    def touch(X,Y):
        assert len(X)==len(Y)==k
        return len(X & Y)>=k-1

    def avoids(X,*seq):
        return not any(touch(X,Y) for Y in seq)

    def changes(X):
        for d,h in product(X,(T|E)-X):
            yield d,h,(X-{d})|{h}

    assert avoids(P,J,V,RX) and touch(P,X) and touch(P,Y)
    assert all(touch(Q,W) for Q in (X,RX) for W in (Y,RY))
    assert touch(G,U) and touch(G,J) and not touch(G,V)
    assert touch(K,U) and touch(K,V) and avoids(K,J,T,X)

    gains=[Z for _,_,Z in changes(J) if touch(Z,V) and avoids(Z,X,U)]
    assert len(gains)==2
    assert {tuple(sorted(Z-T)) for Z in gains}=={(b,B),(B,w)}
    for Z in gains:
        assert T-Z=={A,v} and avoids(Z,T,K,X)

    candidates=[]
    for hole,tip in product(T-{a,A}, E-{b,B}):
        owner=(T-{hole})|{tip}
        if not avoids(owner,U,J,V,P,X,RX,Y,RY,G,K):
            continue
        for d,h,O in changes(owner):
            if avoids(O,T,U,J,V,X,P):
                candidates.append((hole,tip,d,h,owner,O))
    assert candidates
    reasons=contacts=exclusive=irrelevant=0
    for vr,cr,dr,er,W,O in candidates:
        if cr==e and er!=B and dr in {a,A}:
            irrelevant+=1
            assert not touch(O,RX)
        if not touch(O,RX):
            continue
        if cr==e:
            assert er==B
            exclusive+=1
            continue
        assert (vr,dr,er)==(v,A,e)
        reasons+=1
        for Z in gains:
            if touch(W,Z):
                assert Z-T=={B,w} and cr==w
                continue
            assert avoids(O,K,Z)
            for hp,bp,dp,ep,Vp,Op in candidates:
                if hp==v or bp in {cr,e} or not avoids(Op,W,O):
                    continue
                if not avoids(Vp,W,O,Z):
                    continue
                if touch(Op,Z):
                    contacts+=1
                    assert Z-T=={B,w}
                    assert (dp,bp,ep)==(v,w,B)
    assert min(reasons,contacts,exclusive,irrelevant)>0
    print("rank",k,"options",len(candidates),"witnesses",reasons,
          "extra contacts",contacts,"A cases",exclusive,"exclusions",irrelevant)


if __name__=="__main__":
    for k in range(5,10):
        run(k)

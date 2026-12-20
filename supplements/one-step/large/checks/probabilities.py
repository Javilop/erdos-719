"""Exact controls for the two local lemma arguments in Part C.
Copyright (c) 2026 Javi Lopez, with OpenAI Codex (GPT-6). MIT.
Python 3.10+ without -O. No third-party modules.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit('enable assertions')

R, P = F(21,130), F(27,50)
C0,C1,C2 = F(4,3), F(6,5), F(21,20)

def budgets(k):
    return ((C0,k+1,k+1),(C1,12,6),(C2,4,2))

def charge(m):
    return 0 if m>=4 else 1 if m>=2 else 2

def draw(k,m,l):
    N=k//2
    if m>=N:
        return [(m//2,F(1))]
    a=F(m*(m-1),N+m-1)
    b=int(a)
    return [(b,1+b-a)]+([(b+1,a-b)] if a>b else [])

def donor(k,m,l):
    N=k//2
    M=N+1-m
    assert k-1-(k-1)//2-(m+l-1) == M-l >= 0
    assert 1<=m<=m+l<=(k+1)//2
    c,H,B=budgets(k)[charge(m)]
    internal=outside=shared=total=loose=second=0
    for z,weight in draw(k,m,l):
        q=m-2*z
        assert weight>0 and q>=0
        if m>=N:
            assert q<=1
            internal+=weight*F(1,2*(m-1))
            if q:
                shared+=weight*F(1,m*(m-1)*(m-2))
            total+=weight*m
        else:
            loose+=weight*q
            second+=weight*q*q
            if m>=2:
                internal+=weight*F(z,m*(m-1))
                shared+=weight*F(q*(q-1),m*(m-1)*M*M)
            outside+=weight*F(q,m*M)
            total+=weight*(m+F(l*q,M))
    if m<N:
        assert loose==F(m*M,N+m-1)>=1
        assert second-loose**2<=1
        assert max(internal,outside)==F(1,N+m-1)
        if m==2:
            assert shared==F(1,N*N-1)
        if m>=3:
            assert shared<=F(m,(m-1)*(N+m-1)**2)
    assert c*max(internal,outside)<=min(R,F(8,3*(k+1)))
    assert c*shared<=R**2
    assert total<=m+l and total*2<=H and 2*m<=B

def orientations(indices,z):
    # All directed matchings with z arcs, the head being the donor.
    if z==0:
        yield ()
        return
    if 2*z>len(indices):
        return
    a,*others=indices
    yield from orientations(others,z)
    for b in others:
        for tail in orientations([x for x in others if x!=b],z-1):
            yield ((a,b),)+tail
            yield ((b,a),)+tail

def small_matchings():
    count=0
    for m in range(1,9):
        for z,weight in draw(15,m,0):
            expected=1
            for i in range(z):
                expected=expected*(m-2*i)*(m-2*i-1)//(i+1)
            n=0
            edges=Counter()
            unpaired=Counter()
            both=Counter()
            meetings=0
            for arcs in orientations(list(range(m)),z):
                n+=1
                used={i for a,b in arcs for i in (a,b)}
                idle=set(range(m))-used
                assert len(used)==2*z
                edges.update(arcs)
                unpaired.update(idle)
                both.update(combinations(sorted(idle),2))
                if m>=7 and idle:
                    # For a fixed letter of donor 0, count simultaneous
                    # omissions at positions 1 and 2.
                    x,=idle
                    for _,donor in arcs:
                        for letter in (0,1):
                            targets={a for a,b in arcs if b==0}
                            if donor==0 and letter==0:
                                targets.add(x)
                            meetings+=int({1,2}<=targets)
            assert n==expected
            count+=n
            for a in range(m):
                assert m*unpaired[a]==n*(m-2*z)
                for b in range(m):
                    if a!=b:
                        assert m*(m-1)*edges[a,b]==n*z
                    if a<b:
                        assert m*(m-1)*both[a,b]==n*(m-2*z)*(m-2*z-1)
            if m==7:
                assert F(meetings,2*z*n)==F(1,m*(m-1)*(m-2))
    print("oriented matchings",count)

def colors():
    count=0
    for t in (0,1,2):
        Z=set(range(t+2))
        options=list(map(set,combinations(Z,t)))
        for number in range(1,5):
            for pairs in product(options,repeat=number):
                used=set.union(*pairs)
                if len(used)!=number*t:continue
                allowed={a for pair in pairs for a in Z-pair if Z-{a}-used}
                assert len(allowed)<=2
                count+=1
    print("patterns for two colours",count)


def C(k):
    x=F(k-4,k-5)*(comb(k-1,2)+3*(k-2))
    assert x==F(k*k+4*k-2,2)+F(15,k-5)
    return x

def rich(k,allow=4):
    r=min(R,F(8,3*(k+1)))
    assert C2*F(2,k-2)<=r and C1*F(2,k)<=r and C1*F(1,k-1)<=r
    X=max(comb(k-9+2*j,j)*C0**j*R**(k-9+j)for j in range(4))
    if k==15:
        assert X==F(323595574533,8284765135156250)
    amounts=[]
    for c,H,B in budgets(k):
        x=c*H*(k-2)*r**allow+comb(k-1,2)*B*X
        assert x+F(1,100000)<1-1/c
        amounts.append(x)
    return amounts

def weight():
    assert R<F(41,100)**2
    for j,u,v,b in ((0,1,10,F(7,5)),(1,1,6,F(5,3)),(2,1,3,F(3)),
                    (3,3,5,F(7)),(4,1,1,F(20))):
        assert P**(4-j)<=F(u,v) and b**v>=20**u
        assert (b if not j else 1+F(41,100)**j*b) < F(17,10)
    assert F(17,10)**4/20<F(1,2)
    assert 16*15*13*15*F(1,2**35)<F(1,100000)

def omit(k,n):
    D=k-1-n
    target=F(9*n,20)
    p=(2-target)/D
    assert 0<=target<=min(n,2)
    assert p*D+target==2
    return p

def simple(k,cap=F(1,4),lng=0):
    X=F(39,50)*P**(k-9+lng)/(k-4)
    assert k-1-3-k//2>=4 and 2*(k-7)>k
    assert C1*F(9,20)==P and F(27,25)/2==P
    for n in range(4):
        D=k-1-n
        assert C1*omit(k,n)<=P
        assert C(k)>=F(D,D-1)*(comb(k-1,2)+3*(k-2))
    assert X==max(C1*omit(k,n)*P**(k-1-n-5+lng) for n in range(4))
    a=3*(k-2)*X
    b=X*(cap*C(k)+(k-2)*2*C1/P)
    assert a<F(2,27) and b<F(1,6)
    return a,b

def coupling():
    total=0
    for k in range(15,21):
        for n in range(4):
            support=range(k-1)
            q=F(9*n,20)
            weights={}
            for pair in combinations(support,2):
                j=sum(i<n for i in pair)
                p=max(0,1-abs(q-j))
                if p:weights[pair]=p/(comb(n,j)*comb(k-1-n,2-j))
            assert sum(weights.values())==1
            for i in support:
                p=sum(w for pair,w in weights.items() if i in pair)
                assert p==(F(9,20) if i<n else omit(k,n))
                changed=Counter()
                target={x:w/p for x,w in weights.items() if i in x}
                for pair,w in weights.items():
                    if i in pair:
                        changed[pair]+=w
                    else:
                        for x,r in target.items():
                            changed[x]+=w*r
                            total+=1
                assert changed==target
    print("conditional resampling transitions",total)

def main():
    small_matchings()
    colors()
    weight()
    coupling()
    total=0
    for k in range(15,65):
        for m in range(1,1+(k+1)//2):
            for l in range(1+(k+1)//2-m):
                donor(k,m,l)
                total+=1
    print("donor cases",total)
    for k in range(15,101):
        r,s=rich(k),simple(k)
        assert C(k+1)-C(k)>=16
        assert C(k+1)<C(k)*F(6,5)
        if k<=16:
            print("rich",k,*r)
            print("single",k,*s)
        if k>=16:
            assert all(x<y for x,y in zip(r,old_r))
            assert all(x<y for x,y in zip(s,old_s))
        old_r,old_s=r,s
    for j,f in enumerate((lambda:rich(15,3),lambda:simple(15,1),
                          lambda:simple(15,lng=-1))):
        try:
            f()
        except AssertionError:
            print("negative control",j+1,"detected")
        else:
            raise RuntimeError("missed negative control")
    print("OK")

if __name__=="__main__":
    main()

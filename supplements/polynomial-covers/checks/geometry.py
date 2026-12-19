"""Finite local controls for the price proof. Pure Python with integer masks."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from math import comb

def must(test,note):
    if not test:raise AssertionError(note)
def row(k):
    return (1<<k)-1
def change(A,i,x):
    must(A>>i&1 and not (A>>x&1),'swap')
    return A^(1<<i)^(1<<x)
def near(A,B,k):
    return (A&B).bit_count()>=k-1

# Owners of f use distinct deleted and added points, so this normalization
# covers their incidences with any neighbour of f, up to renaming.
def around(k):
    f=row(k)
    numbers=Counter()
    for b in range(2,k+1):
        owners=[change(f,i,k+i) for i in range(b)]
        common=Counter()
        external=Counter()
        for i,x in product(range(k),range(k,k+b+1)):
            # One representative for x outside the support of the owners.
            g=change(f,i,x)
            if g in owners:continue
            base=any((f&g)&~u==0 for u in owners)
            J=[j for j,u in enumerate(owners) if near(u,g,k)]
            must(J==[j for j in range(b) if i==j or x==k+j],'shared owners')
            must(len(J)<=2 and (base==(i<b)),'base')
            common[len(J)]+=1
            if len(J)==0:must(not base,'zero overlap')
            if len(J)==1 and not base:external[i,J[0]]+=1
            if len(J)==2:
                must(base and x!=k+b,'two-overlap location')
                u,v=(owners[j]for j in J)
                core=u&v;left=u^core;right=v^core
                must(core.bit_count()==k-2 and left.bit_count()==right.bit_count()==2,'grid')
                cells=[core|(1<<a)|(1<<z) for a,z in product(range(2*k),repeat=2) if left>>a&1 and right>>z&1]
                must(f in cells and g in cells and len(cells)==4,'grid cells')
                r,h=cells.index(f),cells.index(g)
                must(r+h!=3,'diagonal')
                must(all(near(A,B,k)==(i+j!=3) for (i,A),(j,B) in combinations(enumerate(cells),2)),'grid conflicts')
        must(common[2]==b*(b-1),'two overlap count')
        must(len(external)==b*(k-b) and all(t==1 for t in external.values()),'external uniqueness')
        numbers+=common
    return tuple(numbers[i] for i in range(3))

@lru_cache(None)
def all_masks(lengths):
    # Bits stand for simultaneous choices from every legal direction list.
    opts=list(product(*map(range,lengths)))
    masks=[[0]*d for d in lengths]
    for j,S in enumerate(opts):
        for i,x in enumerate(S):masks[i][x]|=1<<j
    return masks,(1<<len(opts))-1

def tips(k,b):
    # First-use order for fresh symbols beyond the owner tips.
    def gen(i,prefix,m):
        if i==b:
            yield prefix
            return
        for y in range(k,m+1):
            if y!=k+i:
                yield from gen(i+1,prefix+(y,),max(m,1+y))
    return gen(0,(),k+b)

def switches(k,b):
    f=row(k)
    owners=[change(f,i,k+i) for i in range(b)]
    trial=patterns=prefixed_equal=0
    for ys in tips(k,b):
        options=[]
        for i,y in enumerate(ys):
            legal=[]
            for d in range(k):
                if d==i:continue
                g=change(owners[i],d,y)
                if any(near(g,u,k) for j,u in enumerate(owners) if j!=i):continue
                must(not near(g,f,k),'avoiding replacement')
                legal.append((d,g))
            options.append(legal)
        if min(map(len,options))<2:continue
        patterns+=1
        masks,good=all_masks(tuple(map(len,options)))
        pref=[0]*b
        for i,j in combinations(range(b),2):
            mutual=(ys[i]==k+j and ys[j]==k+i)
            if mutual:pref[i]+=1;pref[j]+=1
            for u,(d,g) in enumerate(options[i]):
                for v,(e,h) in enumerate(options[j]):
                    overlap=near(g,h,k)
                    must(overlap==((d==j and e==i and ys[i]==ys[j]) or (mutual and d==e)),'exact conflict rule')
                    if overlap:good&=~(masks[i][u]&masks[j][v])
        for y in set(ys):
            occupied=sum(pref[i] for i,z in enumerate(ys) if z==y)
            must(occupied<=1,'reciprocal selections')
            if occupied and ys.count(y)>1:prefixed_equal+=1
        # Independently check all choices of two legal options per owner.
        def test(i,alive):
            nonlocal trial
            must(alive!=0,'no simultaneous choices')
            if i==b:
                trial+=1
            else:
                for a,c in combinations(masks[i],2):test(i+1,alive&(a|c))
        test(0,good)
    return patterns,trial,prefixed_equal

def coins():
    # Integrate the independent coins for every owner subset and diagonal
    # state, with adjacent doubles in different diagonals when both apply.
    h=Q(1,3)
    s=Q(2,5)
    w={j:h**j/((j+1)*(1-h**(j-1))) for j in range(2,6)}
    H=max((1+(j==2))*w[j]/s**(j-1) for j in w)
    p={j:(1+(j==2))*w[j]/(s**(j-1)*H) for j in w}
    must(0<min(p.values())<=max(p.values())<=1,'coin bias')
    classes=0
    for b,c,l in product(range(2,6),range(2,6),range(3)):
        u=b+c-l
        first=row(b);last=row(c)<<(b-l)
        same=(b==c==2 and l==2)
        directions=([(0,1),(1,0)] if same else list(product([0,1] if b==2 else [1],[0,1] if c==2 else [1])))
        only=joint=Q(0)
        for mask in range(1<<u):
            if first&~mask:continue
            size=mask.bit_count()
            mass=s**size*(1-s)**(u-size)/len(directions)
            for x,y in directions:
                only+=x*p[b]*mass
                if not last&~mask:joint+=x*y*p[b]*p[c]*mass
        must(only==s*w[b]/H,'marginal')
        target=0 if same else w[c]*s**(1-l)/H
        must(joint/only==target,'conditional probability')
        if same:must(joint/only!=w[c]/(s*H),'negative control, dropped diagonal')
        if b==2 and c>=3 and l==2:must(target!=w[c]/H,'negative, shared second owner')
        classes+=1
    return classes

def negative():
    k=5
    f=row(k);u=change(f,0,k);v=change(f,1,k+1)
    # With a single remaining choice for each owner the exchange fails.
    L=[change(u,k,k+2),change(u,1,k+2)]
    R=[change(v,k+1,k+2),change(v,0,k+2)]
    must(all(not near(a,v,k) for a in L) and all(not near(a,u,k) for a in R),'private choices')
    must(not any(all(not near(a,b,k) for a,b in combinations(H,2)) for H in combinations([u,v,f]+L+R,3)),'negative one choice')
    # A two-overlap edge may join a double to a triple.
    g=change(f,0,k+1)
    m=[u,v,change(g,2,k+2)]
    must(all(not near(a,b,k) for a,b in combinations(m,2)),'mixed owners')
    must([sum(near(a,b,k) for b in m) for a in (f,g)]==[2,3] and near(f,g,k),'mixed example')
    # Tying the shared tip to a third owner never removes the equal-tip rule.
    h=change(f,2,k+2)
    a=change(u,1,k+2);b=change(v,0,k+2)
    must(near(a,b,k) and not any(near(p,q,k) for p,q in ((a,v),(b,u),(a,h),(b,h))),'equal owner-tip conflict')
    # If t=2 and the unshifted s=s0*K/k is used, evaluating the whole
    # charge at K can fail. The shifted rule fixes this.
    def charge(k,shift):
        h=Q(2,k)
        w=h*h/(3*(1-h))
        s=Q(60-shift,k-shift)
        return 2*w/s+2*(k-2)*w+100*(3*h/2+(k-2)*s)
    must(charge(70,0)>charge(60,0) and charge(70,2)<charge(60,2),'unshifted rate control')

if __name__=='__main__':
    for k in range(3,11):print('neighbours',k,*around(k),flush=True)
    for k in (4,5):
        for b in range(2,k+1):
            print('changes k,b,patterns,menus,overlaps',k,b,*switches(k,b),flush=True)
    print('coin classes',coins(),flush=True)
    negative()
    print('negative controls passed')

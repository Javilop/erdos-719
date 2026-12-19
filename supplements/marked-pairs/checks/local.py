"""Finite controls for the graph bound, the geometry and incidence constants."""
from itertools import combinations as choose, product
from math import comb


def require(ok,where):
    if not ok:
        raise ArithmeticError(where)


def graphs(n):
    edges=list(choose(range(n),2))
    def mask(s):
        return sum(1<<i for i,(u,v) in enumerate(edges) if u in s and v in s)
    subsets=[(i,mask(s)) for i in range(n,-1,-1) for s in choose(range(n),i)]
    trip=[m for i,m in subsets if i==3]
    counts=[0,0,0]
    for g in range(1<<len(edges)):
        alpha=next(i for i,m in subsets if not g&m)
        m=g.bit_count()
        lhs=(n-alpha)**2
        red=g
        while True:
            ordinary=g^red
            t=sum(f&ordinary==f for f in trip)
            b=red.bit_count()
            # Minimizing the quadratic in the positive real parameter
            # gives this equivalent inequality, including edgeless graphs.
            require(lhs<=alpha*(m+3*b+t),"graph bound")
            counts[0]+=1
            counts[1]+=lhs>alpha*(m+t)
            counts[2]+=lhs>alpha*(m+3*b)
            if red==0:
                break
            red=(red-1)&g
    require(counts[0]==3**len(edges),"edge states")
    return counts


def geometry():
    cases=0
    for k in (4,5,6):
        base=frozenset(range(k))
        for d in range(1,k+1):
            space=range(k+d+2)
            side=frozenset(range(d,k+d))
            left,right=base-side,side-base
            core=base&side
            near=[]
            corners={}
            for c in choose(space,k):
                s=frozenset(c)
                if len(s-base)<=1 and len(s-side)<=1:
                    near.append(s)
                if d>=3 and len(s-base)==len(s-side)==2:
                    corners.setdefault((s&left,s&right),[]).append(s)
            if d==1:
                require(all(core<=s or s<=base|side for s in near),"line or top")
                require(not any(all(len(a-b)>=2 for a,b in choose(t,2))
                                for t in choose(near,3)),"three common owners")
            if d==2:
                require(len(near)==4,"four common neighbours")
                require(all(sum(len(a-b)==2 for b in near)==1 for a in near),"diagonals")
            if d>=3:
                require(not near,"distant contacts")
                cap={3:18,4:36}.get(d,0)
                require(len(corners)<=cap,"number of patterns")
                for group in corners.values():
                    require(all(len(s-t)==1 for s,t in choose(group,2)),"clique per pattern")
            cases+=1
    print("distance checks",cases)


def incidence():
    # d and e are the sizes of the two groups of sampled owners.
    limits=[0,0,0]
    for d,e in product((1,2,3),repeat=2):
        values=(d*e*36*16,
                (comb(d,2)*e+comb(e,2)*d)*3*4,
                comb(d,2)*comb(e,2)*3)
        limits=[max(a,b) for a,b in zip(limits,values)]
    require(limits==[5184,216,27],"two increments")
    print("two-increment coefficients",*limits)


if __name__=="__main__":
    for n in range(1,6):
        counts=graphs(n)
        if n>=3:
            require(min(counts)>0,"graph controls")
        print("graph order, cases, failures without red cost, without triangle cost",n,*counts)
    geometry()
    incidence()

"""Local charge and association, with exact beta integrals."""
from fractions import Fraction as Q
from math import comb

def must(test,note):
    if not test:raise AssertionError(note)

def local(h,p):
    # One variable. Each pending contact gives a nonempty subset of
    # the other four variables. It suffices for this control to inspect
    # all antichains of such subsets, since supersets add no restriction.
    ns=range(16)
    def price(b):
        if p==0:return h**b/((b+1)*(1-h**(b-1)))
        return (h**b/comb(b+p,b) + b*h**(2*b-1)/
                (2*(2*b-1)*(1-h**(b-1))*comb(p+2*b-1,2*b-1)))
    prices={b:price(b) for b in range(2,6)}
    income=3*h/4 if p==0 else h*(2*p+1)/(p+1)**2
    must(all(prices[b]>prices[b+1] for b in range(2,5)),'unit price')
    tested=0
    slack=1
    def check(family):
        nonlocal tested,slack
        tested+=1
        # Integrate the exact success probability using inclusion-exclusion
        # over unions of failing contacts.
        mass={0:1}
        for z in family:
            for a,b in list(mass.items()):
                mass[a|z]=mass.get(a|z,0)-b
        actual=sum(j*h**(x.bit_count()+1)/(x.bit_count()+1) for x,j in mass.items())
        linear=income-sum(prices[x.bit_count()+1]/(x.bit_count()+1) for x in family)
        must(actual>=linear,'linear lower bound')
        slack=min(slack,actual-linear)
        # Directly count successes given the set of preceding variables
        # to check Harris' product at three interior values.
        for u in (h/3,2*h/3,h):
            rhs=1
            for z in family:rhs*=1-u**z.bit_count()
            lhs=sum(u**x.bit_count()*(1-u)**(4-x.bit_count()) for x in ns if all(z&~x for z in family))
            must(lhs>=rhs,'association')
    def dfs(family,n):
        check(family)
        for t in range(n,16):
            if all(x&~t for x in family):
                dfs(family+[t],t+1)
    dfs([],1)
    return tested,slack

def counts():
    checked=0
    for k in range(4,101):
        j=(k-1)//2
        must(k-((k+2)//2)==j,'top saving')
        for q in range(k+1):
            pairs=q//2
            fixed=q%2
            singles=k-q
            variables=pairs+singles
            must(variables>=k//2 and variables==k-((q+1)//2),'variables')
            must(k-variables<=1+j*(q>=3),'row budget')
            for g in range(pairs+1):
                for v in range(singles+1):
                    cost=2*(pairs-g)+(singles-v)+fixed+g
                    must(k-cost==g+v,'repair charge')
                    checked+=1
    return checked
if __name__=='__main__':
    print('parity checks',counts())
    for p,h in ((0,Q(1,10)),(1,Q(1,3)),(2,Q(2,5)),(3,Q(1,2)),(4,Q(1,4)),(6,Q(1,4))):
        results=local(h,p)
        must(results[0]==167,'antichain count')
        print('antichains',p,h,*results)
    # A trap on the pointwise minimum, as opposed to a trap on one
    # chosen branch, can underestimate its integral.
    trap=Q(1,4)*(1+Q(3,4))
    lower=Q(1,4)+Q(3,4)*Q(2,7)
    must(trap<lower,'negative trapezoid control')
    print('pointwise minimum trapezoid',trap,'integral strictly exceeds',lower)

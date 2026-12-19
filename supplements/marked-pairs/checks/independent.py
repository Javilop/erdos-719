"""Independent cross-check of the 16384 budget. Python integers and Fractions only.

Inputs transcribed from the pairing and marking choices. No result or function
is read from the primary verifier. Marks are computed with full powers,
monotone residuals from raw incidences, and positive prices from their values
at 0,1,2. Directed rounding uses binary Newton roots. The upper integral uses
an odd alternating polynomial for log(1+t).
"""
from fractions import Fraction as R
from math import comb
from collections import Counter

K=1<<14
k1=K-1
q=6563
nlabels=6160000000
p=R('1.2518')/K
weights=tuple(R(z)/K**d for d,z in enumerate(('3.76','7.52','3.66'),2))
acceptance=(1,1,R(1,2),R(5,18)*R(37,36),R(1,4),R(9,64),R(9,64),R(1,64),R(1,128))
eps=R(1,2**92)

def require(cond,where):
    if not cond: raise ArithmeticError(where)

def roundup(t):
    return eps*(t//eps+1)

def root(t,r):
    # Newton from above for the floor r-th root of floor(t * 2^(92r)).
    require(t>0 and r>=2,'root input')
    J=t//eps**r
    v=1<<((J.bit_length()+r-1)//r)
    while True:
        u=((r-1)*v+J//v**(r-1))//r
        if u>=v:break
        v=u
    require((v*eps)**r<=t<((v+1)*eps)**r,'root enclosure')
    return (v+1)*eps

def scaled(v,n=12):
    t=v*(10**n)
    a=t.numerator//t.denominator
    return ('-' if a<0 else '')+str(abs(a)//10**n)+'.'+str(abs(a)%10**n).zfill(n)

def exact_marks():
    require(all(q%i for i in range(2,q)),'prime')
    def avg(m,j):
        numerator=sum(acceptance[d]*comb(m,d)*(q-1)**(8-d) for d in range(j,9))
        return numerator*R((q-1)**(m-8),q**m)
    probability=(1-R(comb(k1,2),nlabels))*(1-R(1,q-1)-R(nlabels,q**3))*avg(k1,0)/q
    four=(avg(k1-1,1)**2+R(k1-1,q*q))*R(K*k1,8*q**2*comb(K,4))
    upper=(3*p/k1,3*p/comb(k1,2),four)
    require(probability>p>0,'mark marginal')
    require(all(a<b for a,b in zip(upper,weights)),'joint marks')
    a,b,c=(w/i for i,w in enumerate(weights,2))
    require(a>=2*b>=4*c>0,'moment order')
    print('floor scaled marginal',scaled(K*probability,15))
    print('ceil scaled moments',*(scaled(K**i*z+R(1,10**15),15) for i,z in enumerate(upper,2)))
    return probability,upper

# Lists indexed by every integer log2 interval, instead of a switching test.
phases=([(14,56)]*6+[(17,46)]*4+[(21,35)]*3+[(25,28)]*2+
        [(12,31)]*3+[(18,21)]*4+[(28,14)]*3+[(46,9)]*3)

def pair_data(x,e):
    A,c=phases[e+4]
    theta=R(c,100)
    t=tuple(w/(b*x) for b,w in enumerate(weights,2))
    s=root(2*A*t[-1]**2/theta,5)
    return A,theta,t,s

def coin_ok(A,theta,t,s):
    return 0<s<1 and all(2*A*u*v<=theta*s**(i+j-3) for i,u in enumerate(t,2) for j,v in enumerate(t,2))

def raw_pair(rate,red,A,theta,t,s):
    # rate is 1/Y, not the price per removed contact.
    h,j,u=t
    base=p*rate
    supply=1-theta/4-4*base/2-(4+3*4)*K*h
    simple=6; groups=2; doubles=groups*comb(3,2)
    U=2*(simple*(R(3,4)*base+(K+4)*h)+doubles*3*j/s)
    V=2*(7*simple*4*h+8*h/theta*(simple*R(3,4)*K*base+doubles*3*j/s))
    W=2/theta*(3*3*36*4*4*h*h/s+2*3*comb(3,2)*3*4*h*j/s**2+
               comb(3,2)**2*3*j*j/s**3)
    repeat=groups*2*max(h,j/s,u/s**2)*(1+3*s)*(1+simple*4*h/(theta*s))
    excess=U+V+W+repeat
    plain=2*s*groups*(4*base+K*rate)
    if not red:
        return supply-R(1,A)-plain-excess,supply
    red_plain=7*2*s*K*base
    common=groups**2*2*s*(rate+(K+1)*2*h)+groups*4*h/theta*plain
    tri=A*plain*common/3
    cost=plain+excess+3*(red_plain+excess)+tri
    # Lower the last positive reciprocal term using supply<=1.
    weak=2*supply-R(4,A)+R(2,A*A)-cost
    return weak,supply

def raw_single(rate,x,s):
    require(0<s<1,'single sample')
    initial=max(w/s**(i-1) for i,w in enumerate(weights,2))
    other=(4*3/s+4*K)*weights[0]
    return 1-(initial+other)/x-(4*p+K*s)*rate

def solve(fn,quadratic):
    a=fn(0);b=fn(1);c=fn(2)
    curvature=(2*b-c-a)/2
    slope=a-b-curvature
    require(a>0 and slope>0 and (curvature>0 if quadratic else curvature==0),'price residual')
    if quadratic:
        upper=(slope+root(slope*slope+4*a*curvature,2))/(2*a)
    else:
        upper=slope/a
    y=roundup(upper)
    require(fn(1/y)>0,'upper charge')
    require(fn(2/y)<0,'negative control at half charge')
    return y

def price(x,e):
    if e<24:
        data=pair_data(x,e)
        A,theta,t,s=data
        require(coin_ok(*data),'mixed coin')
        require(not coin_ok(A,theta,t,s/2),'negative coin control')
        red=e<11
        fn=lambda l:raw_pair(l,red,*data)[0]
        y=solve(fn,red)
        margin,supply=raw_pair(1/y,red,*data)
        require(1<A*supply and supply<1,'supply')
        if red:
            margin+=R(2,A*A)*(1/supply-1)
        require(margin>0,'direct target')
        return int(not red),y
    s=root(weights[2]/x,3)*R(19,10)*R(5,4)**(e//4-6)
    return 2,solve(lambda l:raw_single(l,x,s),False)

def cutoff():
    threshold=R(2)**72
    bs=R(2,11)
    es=R(2)*10**7
    s=R(3,5*10**12)
    gap=raw_single(0,threshold,s)-4*bs-K*s*es
    require(gap>0,'high-mass truncation')
    require(gap-K*s*es<0,'negative truncation at double external cap')
    require(max(weights)*1000<threshold*min(bs,es),'overflow reserve')
    print('cutoff inequality gap',scaled(gap))
    return (4*p/bs+K/es)*R(1000,999)

def run():
    prob,upper=exact_marks()
    require(prob<R('1.252')/K,'negative control claim 1.252')
    require(upper[2]>R('3.65')/K**4,'negative control claim 3.65')
    buckets=[R(0)]*3
    minY=None;first=None;counts=Counter()
    for e in range(-4,72):
        for i in range(64,128):
            x=R(i,64)*R(2)**e
            j,y=price(x,e)
            counts[j]+=1
            if first is None:first=y
            if minY is None or minY>y:minY=y
            # log(1+1/i) bounded by truncation through odd degree 7.
            log_upper=sum(R((-1)**(l+1),l*i**l) for l in range(1,8))
            buckets[j]+=minY*log_upper
    print('intervals',*(counts[j] for j in range(3)),'first charge',scaled(first))
    print('charges rounded up',*(scaled(v+R(1,10**12)) for v in buckets))
    final=cutoff()
    total=sum(buckets)+R(1,16)+final
    net=(K-6)*p-total
    print('upward total',scaled(total+R(1,10**12)))
    print('net guaranteed over',scaled(net))
    require(net>R('1.004'),'saving')
    require(net<R('1.02'),'negative target control')
if __name__=='__main__':run()

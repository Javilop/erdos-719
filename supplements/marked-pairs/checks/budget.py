"""Exact arithmetic for the certificate at k=16384. Python 3.10+."""
from fractions import Fraction as F
from math import comb, isqrt

K = 16384
R = K-1
P = F(12518,10000*K)
W2, W3, W4 = F(376,100*K**2), F(752,100*K**3), F(366,100*K**4)
Q, LABELS = 6563, 6160000000
GRID = 64
STOP = 72
# Upper exponent (exclusive), sampling intensity A, floor theta.
PHASES = ((2,14,"0.56"), (6,17,"0.46"), (9,21,"0.35"), (11,25,"0.28"),
          (14,12,"0.31"), (18,18,"0.21"), (21,28,"0.14"), (24,46,"0.09"))

def check(ok, where):
    if not ok:
        raise ValueError(where)

def marks():
    check(all(Q%d for d in range(2,1+isqrt(Q))) and Q>2 and Q%2==1,"field")
    vals = (1,1,F(1,2),F(185,648),F(1,4),F(9,64),F(9,64),F(1,64),F(1,128))
    def g(n,first,last):
        return sum(vals[d]*F(comb(n,d),Q**d)*
                   sum(F((-1)**i*comb(n-d,i),Q**i) for i in range(last+1))
                   for d in range(first,len(vals)))
    marginal = ((1-F(comb(R,2),LABELS))*(1-F(1,Q-1)-F(LABELS,Q**3))*g(R,0,19)/Q)
    four = F(K*R,8*Q**2*comb(K,4))*(g(R-1,1,20)**2+F(R-1,Q**2))
    check(marginal>P>0,"mark density")
    check(3*P/R<W2 and 3*P/comb(R,2)<W3 and four<W4,"mark moments")
    check(W2/2>=2*W3/3>=4*W4/4>0,"order")
    return marginal,four

def upper_root(value,index):
    # Smallest multiple of 10^-21 whose indicated power covers value.
    unit=10**21
    z=(value.numerator*unit**index+value.denominator-1)//value.denominator
    lo,hi=0,1<<((z.bit_length()+index-1)//index)
    while hi-lo>1:
        mid=(hi+lo)//2
        if mid**index>=z:
            hi=mid
        else:
            lo=mid
    ans=F(hi,unit)
    check(ans**index>=value>0,"root")
    return ans

def upward(v):
    scale=10**13
    return F((v.numerator*scale)//v.denominator+1,scale)

def pair_price(x,e):
    _,a,txt=next(t for t in PHASES if e<t[0])
    theta=F(txt)
    h,j,u=W2/(2*x),W3/(3*x),W4/(4*x)
    s=upper_root(2*a*u**2/theta,5)
    check(0<s<1 and 2*a*h*h<=theta*s and 2*a*j*j<=theta*s**3
          and 2*a*u*u<=theta*s**5,"pair coin")
    z=1-theta/4-16*K*h
    base=4*s*(4*P+K)
    # Excess E0+E1/Y. Each ordered pair pays the factor two.
    E0=12*(K+4)*h+36*j/s
    E0+=336*h+288*h*j/(s*theta)
    E0+=2/theta*(5184*h*h/s+216*h*j/s**2+27*j*j/s**3)
    E0+=4*(1+3*s)*max(h,j/s,u/s**2)*(1+24*h/(s*theta))
    E1=(9+72*K*h/theta)*P
    if e>=11:
        d=z-F(1,a)-E0
        check(d>0,"pair denominator")
        y=upward((2*P+base+E1)/d)
        check(z-2*P/y-F(1,a)>E0+(E1+base)/y,"ordinary price")
    else:
        d=2*z-F(4,a)+F(2,a*a)-4*E0
        c=4*P+base+4*E1+42*s*K*P+a*base/3*8*s*2*(K+1)*h
        q=a*base/3*(8*s+8*h/theta*base)
        check(d>0 and c>0 and q>0,"red denominator")
        y=upward(c/d+q/c)
        z0=z-2*P/y
        check(z0>F(1,a),"red mass")
        cf=8*s*(1/y+2*(K+1)*h)+8*h/theta*base/y
        rhs=base/y+4*(E0+E1/y)+42*s*K*P/y+a*base/y*cf/3
        check(2*(z0-F(1,a))**2/z0>rhs,"red price")
    return y

def single_error(x,s):
    check(0<s<1,"single coin")
    return (max(W2/s,W3/s**2,W4/s**3)+12*W2/s+4*K*W2)/x

def single_price(x,e):
    f=F(19,10)*F(5,4)**((e-24)//4)
    s=f*upper_root(W4/x,3)
    d=1-single_error(x,s)
    check(d>0,"single denominator")
    y=upward((4*P+K*s)/d)
    check(d*y>4*P+K*s,"single price")
    return y

def truncate():
    x=F(2)**STOP
    s=F(6,10**13)
    c,l=F(11,2),20000000
    check(single_error(x,s)+4/c+K*s*l<1,"truncation")
    check(1000*W2<min(x/c,l*x),"nearly full")
    return F(1000,999)*(4*P*c+F(K,l))

def ceiling(v,digits=9):
    a=10**digits
    q=-(-v.numerator*a//v.denominator)
    return f"{q//a}.{q%a:0{digits}d}"

def certify(verbose=False):
    m,f=marks()
    if verbose:
        print("mark k times lower bound exceeds",ceiling(K*P))
        print("mark k^4 times upper bound",ceiling(f*K**4))
    total=F(1,16)
    previous=None
    buckets=[F(0)]*3
    for e in range(-4,STOP):
        for i in range(GRID,2*GRID):
            x=F(2)**e*F(i,GRID)
            y=(pair_price if e<24 else single_price)(x,e)
            previous=y if previous is None else min(previous,y)
            # Trapezoidal upper bound on the integral of 1/t.
            charge=previous*(F(1,i)+F(1,i+1))/2
            total+=charge
            buckets[0 if e<11 else 1 if e<24 else 2]+=charge
    if verbose:
        print("intervals",(STOP+4)*GRID)
        for label,v in zip(("red","ordinary","single"),buckets):
            print(label,ceiling(v))
        print("truncation",ceiling(truncate()))
        print("repairs and purchases",ceiling(total+truncate()))
        print("net saving exceeds",ceiling((K-6)*P-total-truncate()-F(1,10**9)))
    check((K-6)*P-total-truncate()>F(251,250),"total")
    return total+truncate()

if __name__=="__main__":
    certify(True)

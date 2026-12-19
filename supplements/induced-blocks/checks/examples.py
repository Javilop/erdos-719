#!/usr/bin/env python3
"""Independent set calculations for the examples in the paper. Python 3.11+."""
from itertools import combinations

def check(ok, text):
    if not ok:
        raise ValueError(text)

def subsets(s,k):
    return {frozenset(c) for c in combinations(s,k)}

def closure(F):
    H = set().union(*(subsets(q,3) for q in F))
    return {q for q in subsets(set().union(*F),4) if subsets(q,3) <= H}

def touch(x,y):
    return len(x & y) >= 3

def packing(F):
    return all(not touch(x,y) for x,y in combinations(F,2))

def packs(F, M=frozenset()):
    yield M
    while F:
        x = min(F, key=sorted)
        F = F-{x}
        yield from packs({y for y in F if not touch(x,y)}, M|{x})

def priv(F,M,x):
    return {q for q in F-M if {y for y in M if touch(y,q)} == {x}}

def named(rows):
    return {frozenset(map(int,r)) for r in rows.split()}

def multiplicity(F,f):
    return sum(f<=q for q in F)

def layers(q):
    A = frozenset(range(3))
    S = A|{3,4}
    F = subsets(S,4)
    N = set()
    for t in range(q):
        z = 5+4*t
        F.add(A|{z})
        for i in A:
            base = (A-{i})|{z+1+i}
            N.add(base|{z})
            F.update(base|{y} for y in (3,4))
    F |= N
    G = F - subsets(S,4)
    check(closure(F)==F,'missing layer row')
    check(packing(N) and all(not touch(x,S) for x in N),'bad N')
    check(all(len(priv(G,N,x))==2 for x in N),'bad replacement count')
    M = (N-{x for x in N if 5 in x}) | {A|{5}} | {
        (A-{i})|{3,6+i} for i in A}
    check(M<=G and packing(M) and len(M)==3*q+1,'bad residual packing')
    check(multiplicity(F,A)==q+2,'low multiplicity')
    if q <= 2:
        best = [M for M in packs(F) if len(M)>=3*q+1]
        check(best and all(len(M)==3*q+1 for M in best),'wrong maximum')
        weak = min(sum(len(priv(F,M,x))<2 for x in M) for M in best)
        check(weak>=1,'unexpected all-rich packing')
        print('layers',q,'maximum',3*q+1,'number',len(best),'minimum weak',weak)
    else:
        print('layers',q,'closure and residual packing checked')

def nonclosed():
    S = frozenset(map(int,'01458'))
    N = named('1234 0235 0136 0127')
    G = N|named('0123 1345 1245 0358 0258 0368 0168 0278 0178')
    F = G | subsets(S,4)
    check(packing(N) and all(not touch(x,S) for x in N),'bad N')
    check(all(len(priv(G,N,x))==2 for x in N),'bad replacement count')
    check(max(map(len,packs(G)))==5,'wrong residual maximum')
    check(max(map(len,packs(F)))==5,'wrong initial maximum')
    new = closure(F)-F
    check(new==named('0125 0135 1235 2345'),'wrong extra rows')
    M = named('0123 2345 0358 0168 0278 0145')
    check(len(M)==6 and packing(M) and M<=closure(F),'bad augmentation')
    check(max(map(len,packs(closure(F))))==6,'wrong closure maximum')
    print('nonclosed example verified, packing numbers 5, 5, 6')

def companion(long):
    # The companion is forced at 2345. The double 0123 saves a face.
    U,V = (frozenset(map(int,r)) for r in ('0123','2345'))
    N = {U,V}
    S = frozenset(map(int,'01456'))
    B = subsets(S,4)
    extra = named('2457') if long else named('1234')
    initial = N | B | named('0124 0125') | extra
    F = closure(initial)
    G = F-B
    check(F-initial==named('0245 1245'),'companion closure')
    check(max(map(len,packs(F)))==3,'companion maximum')
    check(priv(G,N,U)==named('0124 0125'),'wrong double')
    expected = named('0245 1245') | (extra if long else set())
    check(priv(G,N,V)==expected,'wrong companion')
    paid = named('012 013 014 156 456') | subsets(V,3)
    check(len(paid)==9 and all(any(t<=q for t in paid) for q in F),'donor cover')
    if not long:
        unpaid = paid - named('234')
        check(named('1234')=={q for q in F if not any(t<=q for t in unpaid)},
              'failed donor control')
    print('companion cover verified', 'long' if long else 'reciprocal')

if __name__=='__main__':
    for q in (1,2,3,7):
        layers(q)
    nonclosed()
    companion(False)
    companion(True)

"""Sharpness controls. Test the actual block rows against every subset."""
from itertools import permutations,combinations

CASES=[
('0246 0356 1478 1579 2367 2458 3459 6789','24678 02345 35679 14589'),
('0346 1257 0149 0268 1378 2359 4589 6789','12459 35789 04689 12678 01347 02356'),
('0247 0356 1468 1579 2367 2458 3459 6789','02345 35679 24678 14589'),
('0168 0179 2368 2379 4567 4589 67AB 89AB','01467 01589 2367A 2389B 24568 34579 068AB 179AB'),
('0169 0178 2368 2379 4567 4589 67AB 89AB','24568 34579 069AB 178AB 01467 01589 2367A 2389B'),
('0125 0136 2347 89AB CDEF','01234')]

def family(s):return tuple(map(frozenset,s.split()))
def compatible(W):return all(len(f&g)<=2 for f,g in combinations(W,2))
def score(W,B):
    blocks=[[Q-{x} for x in Q] for Q in B]
    def blocked(P,G):return all(any(len(f&g)==3 for f in P) for g in G)
    return max(i-sum(blocked(P,G) for G in blocks) for i in range(len(W)+1) for P in combinations(W,i))
def canon(W):
    U=frozenset().union(*W)
    columns=[frozenset(i for i,f in enumerate(W) if x in f) for x in U]
    return min(tuple(sorted(sum(P[i] for i in c) for c in columns)) for P in permutations(1<<j for j in range(len(W))))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    with open('build/W8') as stream:assert set(stream.read().splitlines())=={s for s,b in CASES[:5]}
    classes=set()
    for s,b in CASES:
        W=family(s);B=family(b)
        assert all(len(f)==4 for f in W) and all(len(Q)==5 for Q in B)
        assert compatible(W) and compatible(B)
        assert all(not f<Q for f in W for Q in B)
        d=score(W,B)
        assert d==4
        if len(W)==8:classes.add(canon(W))
        print(s,'blocks',len(B),'union',len(frozenset().union(*W)),'excess',d)
    assert len(classes)==5

"""Independent coordinate enumeration for the two-incidence lemma.
Javi Lopez, with OpenAI Codex (GPT-6), 2026. MIT.
Run with standard Python 3.10+ and assertions enabled.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product, permutations

H = frozenset(range(7))
d, e = 7, 8
E = frozenset(range(9, 16))
ALL = H | E | {d, e}
U, P = H | {d}, H | {e}
SHAPES = ("AS", "AT", "AB", "BS", "BT", "BB")

def touch(x, y):
    return len(x-y) <= 1

@dataclass(frozen=True)
class Arm:
    code: str
    f: int
    c: int
    h: int
    z: int
    r: int
    V: frozenset
    Q: frozenset
    T: frozenset
    G: frozenset
    L: frozenset
    R: frozenset

    def privs(self):
        return (self.Q, self.R) if self.R else (self.Q,)

    def simple(self):
        return self.code[1] == "S"

def sizes(code):
    return 1+(code[0]=="A")+(code[1]=="T"), 1+(code[0]=="B")+(code[1]=="B")

def make(code, inside, outside):
    f, c = inside[0], outside[0]
    h, z, r = -1, -1, -1
    if code[0] == "A":
        h = inside[1]
        V, Q = (U-{h, f})|{e, c}, (P-{h})|{c}
        T, G, L = (U-{f})|{c}, (U-{f})|{e}, (U-{h})|{c}
        top_add, book_del = f, d
    else:
        z = outside[1]
        V, Q = (H-{f})|{c, z}, (P-{f})|{c}
        T, G, L = (U-{f})|{z}, H|{z}, (U-{f})|{c}
        top_add, book_del = e, z
    R = frozenset()
    if code[1]=="T":
        r = inside[-1]
        R = (V-{r})|{top_add}
    if code[1]=="B":
        r = outside[-1]
        R = (V-{book_del})|{r}
    assert touch(Q, P) and touch(Q, V) and not touch(Q, U) and not touch(P, V)
    assert not touch(T, Q) and not touch(T, P) and touch(T, U) and touch(T, V)
    assert not R or (touch(R, Q) and touch(R, V) and not touch(R, T) and not touch(R, U))
    return Arm(code, f, c, h, z, r, V, Q, T, G, L, R)

def strings(first, width, offset):
    """First occurrence labels. The row on the left has used 'first' symbols."""
    for xy in permutations(range(offset, offset+first+width), width):
        extra = tuple(i-offset for i in xy if i-offset>=first)
        if extra == tuple(range(first, first+len(extra))):
            yield xy

def normalized():
    for a, b in product(SHAPES, repeat=2):
        i, o = sizes(a)
        j, p = sizes(b)
        x = make(a, range(i), range(9,9+o))
        for ins, outs in product(strings(i,j,0), strings(o,p,9)):
            y = make(b, ins, outs)
            if x.f != y.f and x.V != y.V:
                yield x,y

def pair_candidates(u, v):
    if len(u-v)==2:
        for i,j in product(u-v, v-u):
            yield (u&v)|{i,j}

def replacements(u):
    for i, j in product(u, ALL-u):
        yield (u-{i})|{j}

def pair(y, i, j, m, scene):
    return y in scene and not touch(y, m[3-i-j])

def problems(m, private):
    """All losses upon substituting a shown private row at another position."""
    for i,j in permutations(range(3),2):
        if len(private[j])!=1:
            continue
        for q in private[i]:
            if touch(q,private[j][0]):
                yield i,j,q

def candidates(i, j, q, M, pool):
    return frozenset(x for x in pool if not touch(x, q) and
                     not touch(x, M[3-i-j]) and touch(x, M[i]) and touch(x, M[j]))

def four(live, nb, left=4):
    while live.bit_count() >= left:
        if left==1:
            return True
        hi = live.bit_length()-1
        live ^= 1<<hi
        if four(live&nb[hi],nb,left-1):
            return True
    return False

def completions(x, y, stats, at=0, plus=None, skip=''):
    m = (U,x.V,y.V)
    priv = [(P,), x.privs(), y.privs()]
    if plus:
        priv[at] += (plus,)
    stats['extra' if plus else 'base'] += 1
    if any(touch(a,b) for a,b in combinations(m,2)):
        return []
    for i, group in enumerate(priv):
        for p in group:
            if p==m[i] or (skip!="privacy" and any(touch(p,m[j]) != (i==j) for j in range(3))):
                return []
        if not all(touch(a,b) for a,b in combinations(group,2)):
            return []
    pool = sorted({q for u,v in combinations(m,2) for q in pair_candidates(u,v)},key=sorted)
    stats['subsets'] += 1<<len(pool)
    assert len(pool)<=12
    forced = set()
    if skip!="rich":
        for i, arm in enumerate((x,y),1):
            if not arm.simple():
                if not pair(arm.G,0,i,m,pool):
                    return []
                forced.add(arm.G)
    demands = [] if skip=="singles" else [candidates(*arg,m,pool) for arg in problems(m,priv)]
    if not all(demands):
        return []
    optional = [p for p in pool if p not in forced]
    fixed = list(m)+[p for group in priv for p in group]+list(forced)
    fam = fixed+optional
    neighbors = [sum(1<<j for j,u in enumerate(fam) if not touch(p,u)) for p in fam]
    start = (1<<len(fixed))-1
    accepted = []
    for bits in range(1<<len(optional)):
        use = forced|{p for j,p in enumerate(optional) if bits>>j&1}
        if any(use.isdisjoint(group) for group in demands):
            continue
        if skip!="packing" and four(start|(bits<<len(fixed)),neighbors):
            continue
        accepted.append(use)
    stats['passing'] += len(accepted)
    return accepted

class Discrepancy(Exception):
    pass

def need(ok,name):
    if not ok:
        raise Discrepancy(name)

def inspect(x,y,stats,histo,skip=''):
    m = (U, x.V, y.V)
    scenes = completions(x,y,stats,skip=skip)
    if not scenes:
        return
    stats['accepted'] += 1
    histo[x.code,y.code] += 1
    if x.code[0]!=y.code[0]:
        a,b = (x,y) if x.h!=-1 else (y,x)
        if a.simple():
            need(a.h!=b.f and a.c==b.z, 'mixed geometry')
            return
        stats['mixed'] += 1
        need(not b.simple() and a.code[1]==b.code[1] and len(a.V-b.V)==3,'mixed types')
        need(all(touch(i,j) for i in a.privs() for j in b.privs()),'mixed survival')
        target = a if a.code[1]=="T" else b
        for p in replacements(target.V):
            if p not in target.privs():
                need(not completions(x,y,stats,m.index(target.V),p,skip),'third row')
        return
    if x.h!=-1:
        need(x.h!=y.f and x.f!=y.h,'opposite direction')
        if x.h!=y.h:
            return
    elif x.z==y.z:
        need(x.simple() and y.simple(),'repeated colour')
        return
    stats['comparable'] += 1
    if x.simple():
        need(all(not pair(x.T,0,1,m,s) for s in scenes),'two owners')
    use = [s for s in scenes if pair(x.G,0,1,m,s)]
    if not use:
        return
    stats['primary'] += 1
    stats['suitable'] += len(use)
    need(all(pair(y.G,0,2,m,s) for s in use),'second gain')
    if y.simple():
        need(all(pair(y.L,0,2,m,s) for s in use),'companion gain')
    need(not touch(y.V,x.T) and not touch(y.G,x.T) and not touch(y.G,x.Q),'gain avoidance')
    if x.h==-1:
        need(x.c!=y.z and x.z!=y.c,'crossed colours')
    def good(p):
        return all(not touch(p,q) for q in (x.T,x.Q,y.G))
    need(good(y.Q)==(x.h==-1 and x.c!=y.c),'first choice')
    if good(y.Q) or good(y.L if y.simple() else y.R):
        return
    stats['delayed'] += 1
    need(not y.simple() and all(touch(x.Q,r) for r in y.privs()), 'delayed case')
    for p in replacements(y.V):
        if not touch(x.Q,p):
            for s in completions(x,y,stats,2,p,skip):
                if pair(x.G,0,1,m,s):
                    stats['private'] += 1
                    need(not touch(p,y.T) and good(p),'third option')
    for s in use:
        if candidates(1,2,x.Q,m,s):
            stats['exceptions'] += 1
            need(not x.simple() and x.r==(y.c if x.h!=-1 else y.f),'exceptional coordinate')

def run():
    n=sum(len(tuple(permutations(H,i)))*len(tuple(permutations(E,o))) for i,o in map(sizes,SHAPES))
    print("labelled arms",n)
    assert n==7056
    stats,histo=Counter(),Counter()
    for x,y in normalized():
        inspect(x,y,stats,histo)
    expected=dict(base=710,accepted=132,mixed=4,comparable=70,primary=70,
                  suitable=628,delayed=6,private=120,exceptions=24,
                  extra=608,subsets=321024,passing=2772)
    for k in expected:
        print(k,stats[k])
    assert stats==expected
    for (a,b),c in sorted(histo.items()):
        print(a,b,c)
    # With the other conditions intact the rich-pair gain test is redundant.
    # A two-owner request, with P and the other option R, augments that pair.
    for test in ('packing','singles','privacy','rich'):
        checks = Counter()
        try:
            for x,y in normalized():
                inspect(x,y,checks,Counter(),test)
        except Discrepancy as failure:
            print("omitting",test,"detected",x.code, y.code, failure)
            continue
        assert test=="rich" and checks==stats
        print("redundant gain test confirmed")
    print("OK")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use standard Python with assertions enabled")
    run()

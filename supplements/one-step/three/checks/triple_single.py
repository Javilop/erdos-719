"""Independent test of the designated-position table in rank three.
Javi Lopez with OpenAI Codex (GPT-6), 2026. MIT.
Enumerates labelled injections, then extends by checking the actual
private lists after every step. Ground set at most ten.
"""
from functools import lru_cache
from collections import Counter
from itertools import permutations,combinations

# First representative 012, private row 013, direction 02.
modes = {
    'S': (['012 013','234 134 345','046 456'],'024'),
    'V2': (['012 013','245 345','046 036 346'],'024'),
    'V3': (['012 013','245 345','046 036 346 034'],'024'),
    'A': (['234 134'],''),
    'B': (['045 034'],'')
}

@lru_cache(None)
def pairs(a):
    return sum(1<<(10*i+j) for i,j in combinations(range(10),2)
               if a>>i&1 and a>>j&1)

def hit(a,b):
    return (a&b).bit_count()>=2

def rows(kind,perm=range(7)):
    def convert(s):
        return sum(1<<perm[int(x)] for x in s)
    data,paid=modes[kind]
    return [[convert(s) for s in group.split()] for group in data],convert(paid)

def valid(left,right):
    m={}
    required={s for s in [left[1],right[1]] if s}
    for a,*ps in left[0]+right[0]:
        if m.setdefault(a,set(ps))!=set(ps):
            return
    if any(hit(a,b) for a,b in combinations(m,2)):
        return
    for a,ps in m.items():
        if any(not hit(x,y) for x,y in combinations(ps,2)):
            return
        if any({v for v in m if hit(p,v)}!={a} or p==a for p in ps):
            return
    if any(sum(hit(x,v) for v in m)<2 for x in required):
        return
    return m,required

def possible(m,required,omit_rich=False,omit_pack=False):
    base=frozenset(m).union(*m.values(),required)
    full=set(sum(1<<i for i in t) for t in combinations(range(10),3))
    available={x for x in full-base if sum(hit(x,u) for u in m)>=2}
    constraints=set()
    for a,L in m.items():
        for q in L:
            changed=set(m)-{a}|{q}
            for v in changed:
                if v!=q and omit_rich and len(L)>=2 and len(m[v])>=2:
                    continue
                def private(p):
                    return p not in changed and hit(p,v) and all(
                        not hit(p,y) for y in changed if y!=v)
                if any(private(p) for p in base):
                    continue
                pool=frozenset(p for p in available if private(p))
                if not pool:
                    return False
                constraints.add(pool)

    @lru_cache(None)
    def augment(F,r):
        if len(F)<r:
            return False
        if not r:
            return True
        x=next(iter(F))
        return (augment(frozenset(y for y in F if not pairs(x)&pairs(y)),r-1)
                or augment(F-{x},r))
    def solve(F):
        if not omit_pack and augment(F,len(m)+1):
            return False
        missing=next((x for x in constraints if x.isdisjoint(F)),None)
        if missing is None:
            return True
        return any(solve(F|{v}) for v in missing)
    return solve(base)

def main():
    types=('S','V2','V3')
    results=[]
    for src in types:
        left=rows(src)
        for label in ('same','opposite')+types:
            count=Counter()
            for typ in (('A','B') if label not in types else (label,)):
                width = dict(A=1,B=2).get(typ,3)
                for inj in permutations(range(4,10),width):
                    fixed=(0,1,2,3) if label=="same" else (1,0,2,3)
                    instance=valid(left, rows(typ,fixed+inj))
                    count['labelled']+=1
                    new=tuple(x for x in inj if x>=7)
                    if new!=tuple(range(7,7+len(new))):
                        continue
                    count['base']+=1
                    if instance is None:
                        continue
                    count['valid']+=1
                    if possible(*instance):
                        assert label=="same" and typ=="B"
                        count['ok']+=1
                    else:
                        count['omit_rich']+=possible(*instance,omit_rich=True)
                        count['omit_pack']+=possible(*instance,omit_pack=True)
            assert count['labelled']==(120 if label in types else 36)
            assert count['base']==(34 if label in types else 17)
            out=tuple(count[k] for k in ('valid','ok','omit_rich','omit_pack'))
            print(src,label,*out)
            results.append(out)
    assert [r[:2] for r in results]==[(3,2),(5,0),(0,0),(9,0),(9,0)]+[
        (4,1),(10,0),(9,0),(12,0),(12,0)]*2
    assert sum(r[2] for r in results)==results[8][2]==2
    assert sum(r[3] for r in results)>2
    print("OK")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("use Python with assertions enabled")
    main()

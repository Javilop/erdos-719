"""Independent audit of four-set table using exchange graph of all packings."""
from itertools import combinations as choose
if not __debug__:
    raise RuntimeError("Run these checks with Python assertions enabled.")
def asrow(w): return frozenset(w)
def touch(x,y): return len(x & y)>=3
def valid(ms,ps):
    return not any(touch(a,b) for a,b in choose(ms,2)) and all(all(touch(x,m)==(j==i) and x!=m for j,m in enumerate(ms)) for i,x in enumerate(ps))
def key(ms,ps):
    def one(r):
        return sorted(tuple(int(s in w) for w in rows) for rows in [tuple(ms[i] for i in r)+tuple(ps[i]for i in r)] for s in set.union(*(set(w)for w in rows)))
    return tuple(min(one(r) for r in ([list(range(2))] if len(ms)==2 else [(0,1,2),(0,2,1)])))
def completions(M,P,must=(),alt=()):
    h=len(M)
    # Enumerate 4-subsets directly, ignoring formulas for common neighbors.
    allrows=[frozenset(c) for c in choose(sorted(set().union(*M)),4)]
    shared=[x for x in allrows if sum(touch(x,m) for m in M)>=2]
    base=list(M)+list(P); rows=base+shared
    def legal(ids):return all(not touch(rows[i],rows[j]) for i,j in choose(ids,2))
    def mask(s):return sum(1<<j for j in s)
    larger=[mask(t) for t in choose(range(len(rows)),h+1) if legal(t)]
    pack=[mask(t) for t in choose(range(len(rows)),h) if legal(t)]
    start=(1<<h)-1
    # Label edges by the deleted row. Endpoints share h-1 rows.
    moves={p:[] for p in pack}
    for x,y in choose(pack,2):
        if (x^y).bit_count()==2:
            moves[x].append((y,x&~y));moves[y].append((x,y&~x))
    def accepted(t):
        if any(not (p&~t) for p in larger):return False
        reach={start}
        for depth in range(3):
            new=set()
            for p in reach:
                changed=set()
                for q,v in moves[p]:
                    if not (q&~t): new.add(q);changed.add(v)
                if len(changed)<h:return False
            reach=new
        return True
    count=0
    for extra in range(1<<len(shared)):
        if accepted((extra+1)*(1<<(2*h))-1):
            count+=1
            g={rows[i+2*h] for i in range(len(shared)) if extra>>i&1}
            assert all(asrow(x) in g for x in must)
            if set(must)=={'0134','0237'}:
                assert ({asrow('0125'),asrow('0136')}<=g or
                        {asrow('0126'),asrow('0135')}<=g)
            assert not alt or any(asrow(x) in g for x in alt)
    return count

def run():
    U=asrow("0123");P=asrow("0124")
    rows=[asrow(c)for c in choose("012345678",4)]
    one=[(v,q)for q in rows if q!=P and touch(P,q) for v in rows if len(v&U)==2 and valid([U,v],[P,q])]
    classes={}
    for ext in [(x,) for x in one]+list(choose(one,2)):
        ms=[U]+[x for x,y in ext];ps=[P]+[y for x,y in ext]
        if valid(ms,ps):classes[key(ms,ps)]=(ms,ps)
    print("neighbor pairs",len(one),"classes",len(classes))
    assert (len(one),len(classes))==(60,16)
    table=[
        ("0156","0145",6,"",""),("0345","0145",6,"",""),
        ("0156 0178","0145 0147",137,"",""),
        ("0156 0257","0145 0245",2,"0126 0127 0135 0157 0235 0256",""),
        ("0156 0346","0145 0246",2,"0126 0234",""),
        ("0345 1346","0145 0146",2,"0135 0136 0234 0346 1234 1345",""),
        ("0156 0347","0145 0247",10,"0134 0237",""),
        ("0156 2346","0145 0246",10,"","0236 1236"),
        ("0156 0278","0145 0247",4,"0126 0128 0135 0237","")]
    for reps,priv,want,must,alt in table:
        ms=[U]+list(map(asrow,reps.split()));ps=[P]+list(map(asrow,priv.split()))
        classes.pop(key(ms,ps))
        got=completions(ms,ps,must.split(),alt.split())
        print(reps,got);assert got==want
    assert len(classes)==7 and all(completions(*v)==0 for v in classes.values())
    print("all seven excluded classes confirmed")
if __name__=="__main__":run()

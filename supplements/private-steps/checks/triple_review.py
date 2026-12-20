"""Checks on the reduction to triples and on the two mixed configurations."""
from itertools import product, permutations, combinations
from replay import R, hits, require, possible, graph, step_table


def rows(line):
    return tuple(map(R,line.split()))


def strset(s):
    return "".join(sorted(s))


def accepted(rows1,rows2):
    M,P=rows(rows1),rows(rows2)
    require(len(M)==len(P),"incomplete lists")
    h=len(M)
    require(all([j for j,x in enumerate(M) if hits(p,x)]==[i] for i,p in enumerate(P)),"privacy")
    add=tuple(sorted(possible(M),key=strset))
    good=step_table(graph(M+P+add),h)
    results=[]
    for z in range(1<<len(add)):
        if good(((z+1)<<(2*h))-1):
            results.append(R(strset(y) for i,y in enumerate(add) if (z>>i)&1))
    print(rows1,len(add),len(results))
    return results


def table():
    first = accepted("dtw dez tey","dwy dzy eyw")
    tight = R("det dew dty dtz dwz etw twy".split())
    require(len(first)==2 and set(first)=={tight,tight|{"dey"}},"first mixed configuration")
    second = accepted("abd aut dez","abe aue bez")
    require(len(second)==10 and all({"ade","bdz"}<=s and ({"abu","adt"}<=s or
                                 {"abt","adu"}<=s) for s in second),"second mixed configuration")
    pair = accepted("abd aut","abe aue")
    require(len(pair)==6 and all("adt" in s or {"abt","adu"}<=s for s in pair),"two positions")
    require(any(not {"abt","adu"}<=s for s in second),"alternative control")
    require(any("dey" not in s for s in first),"optional row control")


def gain(line, subst=None):
    if subst is not None:
        line=line.translate(str.maketrans(subst))
    A=rows(line)
    return all(len(x)==3 for x in A) and all(not hits(x,y) for x,y in combinations(A,2))


def alternatives():
    M=rows("abd aut dez")
    p,q=rows("abe aue")
    for first in ("adt","abt"):
        fits=set()
        for letter in "abdeztuX":
            for pair in ("de","dz","ez"):
                a=R(pair+letter)
                if len(a)!=3 or a in M or any(hits(a,b) for b in M[:2]) or hits(a,q):
                    continue
                if any(hits(a,x) for x in rows("bde aue "+first)):
                    fits.add(strset(a))
        print("options",first,sorted(fits))
        require(fits == {"Xde","det","bez"}|({"dtz"} if first=="adt" else set()),"unpaired option")
    require(gain("dtz euy bde aet abu"),"mixed augmentation")
    require(gain("abe dyz dew twy adt etu"),"two-position component")
    require(not gain("abe dyz dey twy adt etu"),"mandatory row control")
    print("Direct exchanges checked.")


def opposite():
    # The only optional identifications are between {t,u} and {s,v}.
    count=[0]*4
    for s,v in permutations("svtu",2):
        if s=="v" or v=="s": continue
        T={"s":s,"v":v}
        if s!="t":
            require(gain("bde adt zds aue zvb",T),"two and two")
            count[0]+=1
        if s!="u" and v!="t":
            require(gain("bde abt ezs aue zvb",T),"three and three")
            count[1]+=1
        if v!="t":
            require(gain("bde abt zds aue zvb",T),"three and two")
            count[2]+=1
        else:
            require(gain("bde abt zds aue etz",T),"three and two with coincidence")
            count[3]+=1
    print("Opposite requests",*count)
    require(not gain("bde adt zds aue zvb",{"s":"t"}),"two and two control")
    for f in ["b","f"]:
        for end in ("ezr","zdr"):
            require(gain("bde adt aue zft "+end,{"f":f}),"charged pair")
    require(not gain("bde adt aue zft ezr",{"r":"b"}),"forced point control")


def component():
    # With one further point per private row, three fresh letters suffice.
    M=rows("abd aut dtw dez tey")
    old=rows("abe aue")
    pool="abdteuwzy012"
    lists=[]
    for j,key in enumerate(rows("dt de et"),2):
        opts={R(x) for x in combinations(pool,3)}
        opts={x for x in opts if not key<=x and x not in M and
              [i for i,y in enumerate(M) if hits(x,y)]==[j] and
              all(not hits(x,r) for r in old)}
        lists.append(opts)
    print("Available counts",*map(len,lists))
    for j,a,b,r in [(1,"bde","adt","aue"),(2,"etu","adt","abe")]:
        for Q in lists[0]|lists[j]:
            require(all(not hits(Q,x) for x in rows(a+" "+b+" "+r)),"avoidance at component")
    survivors=sorted(tuple(map(strset,t)) for t in product(*lists)
                     if hits(t[0],t[1]) and hits(t[0],t[2]))
    print("Forbidden component",survivors)
    require(survivors==[("dwy","dyz","ewy"),("twz","ewz","tyz")],"component classification")


if __name__=="__main__":
    table()
    alternatives()
    opposite()
    component()
    print("All checks passed.")

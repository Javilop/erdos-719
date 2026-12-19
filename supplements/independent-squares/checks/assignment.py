"""Audit of the mixed-square assignment. Tests all partially covered double endpoints."""
from itertools import product, combinations
from collections import Counter
from cover import need

def sub(A):
    return [frozenset(B) for n in range(len(A)+1) for B in combinations(A,n)]

# A missing local is '-', a missing contact with a leftover is None.
# E represents exposure, M a mixed edge, O another near opponent and F a far one.
near=[
 ('-',None),('E',None),('M',None),('M',1),('O',None),('O',0),('O',1)]
far=[('-',None),('F',None),('F',0),('F',1)]
labels=(('bcd','qbd'),('abd','qbd'),('bce','zce'),('cpe','zce'))
def check():
    count=Counter()
    for rec in product(near,far,near,far):
        count['profiles']+=1
        old=frozenset(i for i,t in enumerate(rec) if t[0]!='-')
        contacts=[set(labels[i][k]) if k is not None else set() for i,(_,k) in enumerate(rec)]
        tests=[(i,j) for i in old if i<2 for j in old if j>=2]
        impossible=False
        forced=set()
        priorities=set()
        for i,j in tests:
            # A forced helper whenever the contact labels are disjoint or absent.
            if contacts[i]&contacts[j]: continue
            if i==1 and j==3:
                impossible=True
            else:
                forced.add((i,j))
                if rec[i][0]=='M' or rec[j][0]=='M': impossible=True
                if (i,j)==(0,3) and rec[0][0]=='E': priorities.add(0)
                if (i,j)==(1,2) and rec[2][0]=='E': priorities.add(2)
        if (0,2) in forced and len(forced)>1: impossible=True # conflicting fourth points
        if impossible: continue
        count['allowed']+=1
        for new in sub(old):
            if new&priorities: continue
            if {0,2}<=new and rec[0][0]==rec[2][0]=='E': continue # prescribed at one end
            count['remaining']+=1
            sides=[i for i in [0,2] if not {i,i+1}&new or (i+1 not in new and rec[i][0]=='O')]
            need(sides, "no eligible incidence")
            count['free' if any(not {i,i+1}&new for i in [0,2]) else 'near']+=1
    result = tuple(count[k] for k in ('profiles', 'allowed', 'remaining', 'free', 'near'))
    need(result == (784, 129, 592, 461, 131), "assignment counts")
    print("Opposition profiles, allowed, residual cases, free and near assignments", *result)


if __name__ == "__main__":
    check()

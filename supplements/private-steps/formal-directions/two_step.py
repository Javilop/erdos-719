"""One forced diagram for equal tips on two A contacts."""
from itertools import combinations as choose
from controls import check, touch, packing, owners, maximum

def row(s):
    return frozenset(s)

def rows(s):
    return [row(t) for t in s.split()]

m = rows("0123 1345 2346")
p = rows("0124 0145 0246")
base = set(m + p)
extra = {t for t in map(frozenset,choose("0123456",4)) if len(owners(t,m))>=2}
check(len(extra)==10, "common neighbours")
possible = base | extra
for x in rows("1346 3456"):
    check(x in extra and packing([m[0],p[1],p[2],x]), "fourth packable")
    possible.remove(x)

# At each stage the old triple is reachable and each new alternative is forced.
def force(pair,answers):
    check({t for t in possible if packing(pair+[t])}==set(answers),"extension list")
force([m[2], p[1]],rows("0123 1235"))
force([p[0], row("1235")],rows("2346 0236"))
force([m[1], row("0236")],[p[0]])

# Remove only the two-step test. The configuration then actually occurs.
one=base | set(rows("1235 1236"))
check(maximum(one,m), "maximum")
def positive(a):
    return all(any(owners(t,a)=={i} for t in one-set(a)) for i in range(3))
check(all(positive(a) for a in choose(one,3) if packing(a) and len(set(a)&set(m))>=2),
      "one-step positivity")
check(all([t for t in one-set(m) if owners(t,m)=={i}]==[p[i]] for i in range(3)),
      "sole private lists")
bad=[p[0],row("1235"),m[2]]
check(packing(bad) and not positive(bad),"two-step failure")
print("PASS 10 additional candidates, 2 forbiddances, 3 forced lists, one-step counterexample")

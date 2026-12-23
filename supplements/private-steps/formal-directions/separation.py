"""One block of private-steps §12 in rank 3, with all possible starting packings."""
from itertools import product, combinations
from controls import direction, touch, check, packing, owners, feasible, maximum, missed

family = {frozenset((0, int(a), int(b))) for a, b in ('23', '56', '24', '45', '25', '36')}
states = {frozenset(m) for m in combinations(family, 2) if packing(m)}
check(len(states)==6 and all(maximum(family,m) for m in states), "bad maxima")
good = set()
valid = set()
for m in states:
    opts = [[t for t in family - m if owners(t,m) == {i}] for i in range(2)]
    if all(opts):
        good.add(m)
    for p in product(*opts):
        if feasible(3,list(m),dict(enumerate(p)),{0:set(),1:set()}):
            valid.add(m)

def within_two(m):
    # For equal-size packings differing by one row the new row is private
    # because m is maximal and every unchanged row avoids it.
    one = {a for a in states if len(a & m)>=1}
    return {b for b in states if any(len(a & b)>=1 for a in one)}

starts={m for m in states if within_two(m)<=good}
canonical=frozenset((frozenset((0,2,3)),frozenset((0,5,6))))
check(starts=={canonical} and not valid, "hypotheses not separated")
check(not missed(family,[{0,x} for x in (2,5,3)]), "cover")
print("PASS 6 maxima, 5 positive, 1 two-step positive, 0 satisfy Assign, cover size 3")

# Explicit realization of the pooled criterion from the actual rank-three pooled choices.
m = list(canonical)
p = {i: next(t for t in family-canonical if owners(t,m)=={i}) for i in range(2)}
fixed = {u & p[i] for i,u in enumerate(m)}
pending = missed(family,fixed)
check(pending == {frozenset((0,3,6))}, "unexpected unpaid target")
t, = pending
check(all(not touch(t,s) for s in p.values()) and touch(*p.values()), "collision")
for i in range(2):
    j=1-i
    d=direction(m[i],m[j],p[i],p[j])
    check(d == m[i]-t, "direction")
    a=fixed | {m[i]-d}
    check(len(a)==3 and not missed(family,a), "pooled payment")
    check(missed(family,a-fixed)==family-{t,m[i]}, "dropped fixed controls")
print("PASS pooled request, both endpoint choices, missing direction and missing bases detected")

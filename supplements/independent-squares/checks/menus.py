"""Overlap test for the compatibility lemma. Python 3.10 or later."""
from itertools import combinations, permutations
from collections import Counter
from cover import need

def menu(xs):
    a,b,c,d,e,f,g,h = xs
    base = a|b
    return base, c|d, (base|e|f,base|g|h), ((base|c|e,base|d|f),(base|c|g,base|d|h)), ((c,e|g),(d,f|h))

def test(A,B):
    D,C,P,M,K = A
    E,R,Q,N,L = B
    U,V = D|C,E|R
    if (U&V).bit_count() >= 3: return
    for i in range(2):
        if (P[i]&V).bit_count() >= 3 or (Q[i]&U).bit_count() >= 3: return
        if any((m&V).bit_count() >= 3 for m in M[i]): return
        if any((n&U).bit_count() >= 3 for n in N[i]): return
    for i in range(2):
        for j in range(2):
            if P[i]==Q[j]: continue
            if (P[i]&Q[j]).bit_count() >= 3: return
            if any((m&Q[j]).bit_count() >= 3 for m in M[i]): return
            if any((n&P[i]).bit_count() >= 3 for n in N[j]): return
    for i in range(2):
        for j in range(2):
            if P[i]!=Q[j] and all((m&n).bit_count()<3 for m in M[i] for n in N[j]): return 'compatible'
    need(D&V == E&U == 0, "base crosses other row")
    z, = [x for x in dict(K) if x in dict(L) and dict(K)[x]==E and dict(L)[x]==D]
    need(all(any(m & (d|z|e)== (d|z|e) for ms in M for m in ms) and
               any(n & (d|z|e)== (d|z|e) for ns in N for n in ns)
               for d in points if d&D for e in points if e&E), "missing mixed face")
    return 'same' if C==R else 'different'

points = tuple(1<<j for j in range(8))
fresh = tuple(1<<j for j in range(8,16))
def check():
    count = Counter()
    a = menu(points)
    for k in range(9):
        for indices in combinations(range(8), k):
            for values in permutations(points, k):
                # The remaining names are new and distinct from one another.
                x = list(fresh)
                for i, v in zip(indices, values):
                    x[i] = v
                count[test(a, menu(x))] += 1
    total = sum(count.values())
    need(total == 1441729 and count['compatible'] == 384777 and
         count['different'] == 144 and count['same'] == 16, "menu counts")
    print("Partial injections, compatible, incompatible with equal and unequal complements",
          total, count['compatible'], count['same'], count['different'])


if __name__ == "__main__":
    check()

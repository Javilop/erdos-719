#!/usr/bin/env python3
"""Finite selection lemma for removing complete five-point blocks.
Javi Lopez, with OpenAI Codex (GPT-6). Python 3.11 or later. MIT license.
"""
from functools import lru_cache
from itertools import combinations, product

# A set of nonnegative integers is a bit mask, T = {0, 1, 2, 3}.
T = 15

def bits(s):
    while s:
        x = s & -s
        yield x
        s ^= x

def row_union(rows):
    v = 0
    for x in rows:
        v |= x
    return v

def choices(U, short, books):
    """Enumerate lists up to relabelling of as yet unnamed outside points."""
    n = len(U)
    start = 4+n
    stack = []
    def walk(i, free):
        if i == n:
            yield tuple(stack)
            return
        u = U[i]
        drops = [p for p in range(4) if p != i]
        if i < short:
            for p in range(n,4):
                base = u ^ (1<<p)
                for x in range(start,free+1):
                    stack.append((base | (1<<x),))
                    yield from walk(i+1, max(free,x+1))
                    stack.pop()
        elif i < short + books:
            for p in drops:
                base = u ^ (1<<p)
                bad = {4+i}
                if p < n:
                    bad.add(4+p)
                for x in range(4,free+1):
                    if x in bad:
                        continue
                    for y in range(x+1,max(free,x+1)+1):
                        if y in bad:
                            continue
                        stack.append((base | (1<<x), base | (1<<y)))
                        yield from walk(i+1,max(free,y+1))
                        stack.pop()
        else:
            for p,q in combinations(drops,2):
                bad = {4+j for j in (i,p,q) if j < n}
                for x in range(4,free+1):
                    if x in bad:
                        continue
                    stack.append((u ^ (1<<p) ^ (1<<x), u ^ (1<<q) ^ (1<<x)))
                    yield from walk(i+1,max(free,x+1))
                    stack.pop()
    yield from walk(0,start)

def blocks(s, rows):
    # The five block rows are indexed by their omitted points.
    available = s
    for q in rows:
        count = (q & s).bit_count()
        if count == 4:
            raise ValueError('block contains a selected row')
        if count == 3:
            available &= q
    return not available

@lru_cache(None)
def bases(n):
    return tuple((i,j,(17<<i)|(17<<j)) for i,j in combinations(range(n),2))

def obstructions(n, L, fresh):
    if n == 2:
        return
    if n == 3 and not ((L[0]|L[1]|L[2]) & 8):
        for x,y in combinations(bits(fresh),2):
            s = 7|x|y
            if blocks(s,(T,*L)):
                yield s
    for a,b,base in bases(n):
        # Both selected rows at a,b must make contact. Their tips must
        # belong to this support, with room for at most one fresh point.
        if (base&L[a]).bit_count()<2 or (base&L[b]).bit_count()<2:
            continue
        required = (L[a]|L[b]) & fresh
        if required.bit_count()>1:
            continue
        for z in bits(required or fresh):
            s = base|z
            if (s&L[a]).bit_count()!=3 or (s&L[b]).bit_count()!=3:
                continue
            if blocks(s,L):
                yield s

def simultaneous(covered,dummy):
    # Different supports may carry different new points. Give each possible
    # four-point trace its own new label. This can only remove collisions.
    masks = {}
    new = {}
    for i,subset in enumerate(covered):
        for s in sorted(subset):
            if s & dummy:
                if s not in new:
                    new[s] = (s ^ dummy) | (dummy << len(new))
                s = new[s]
            masks[s] = masks.get(s,0) | (1<<i)
    def walk(chosen,left):
        if not left:
            yield chosen
            return
        first = left & -left
        for s,m in masks.items():
            if m&first and all((s&t).bit_count() <= 2 for t in chosen):
                yield from walk((*chosen,s),left&~m)
    yield from walk((),(1<<len(covered))-1)


def allowed(s,U,O,book_count,check_books,check_closure):
    """Necessary conditions on supports, using only the original lists."""
    n = len(U)
    if check_books:
        for i in range(book_count):
            core = T & U[i] & O[i][0]
            p = T ^ core ^ (1<<i)
            if p >= 1<<n and not (s & (1<<i)):
                continue
            if (core&s)==core and all(q & ~U[i] & s for q in O[i]):
                return False
    A = T&s
    if A.bit_count()==2 and check_closure:
        a,b = (x.bit_length()-1 for x in bits(A))
        z = s & (-1 << (4+n))
        for j in bits(T & ~A):
            h = j.bit_length()-1
            # A common fresh tip z at a,b with the same drop h forces a
            # private row with tip z at h. A missing owner h is impossible.
            if all(any((q&z) and not (q&j) for q in O[i]) for i in (a,b)):
                if h>=n or h<book_count or not all(q & z for q in O[h]):
                    return False
            # A cross tip forces a different conclusion when h is absent.
            if h>=n:
                for i,k in ((a,b),(b,a)):
                    if any((q & (16<<k)) and not (q&j) for q in O[i]):
                        if k>=book_count or any(q&j for q in O[k]):
                            return False
    return True

def faces(q):
    return [q^x for x in bits(q)]

def pack(rows):
    return all((x&y).bit_count()<=2 for x,y in combinations(rows,2))

def check(ok, message):
    if not ok:
        raise ValueError(message)

def augmented(U,O,book_count):
    result = list(O)
    for i in range(book_count,len(U)):
        x = (O[i][0] & ~U[i]).bit_length()-1
        if x < 4+len(U):
            j = x-4
            w = T ^ (17<<i) ^ (17<<j)
            data = {t for r in [U[i],U[j],*O[i]] for t in faces(r)}
            check(set(faces(w)) <= data, 'wrong completion')
            result[i] = (*O[i],w)
    return tuple(result)

def assignment_hits(U,options,fresh):
    families = []
    for L in product(*options):
        if not pack(L):
            continue
        hits = set(obstructions(len(U),L,fresh))
        if not hits:
            return None
        families.append(hits)
    check(families,'no packing choice')
    return families

def exceptional(U,O,S):
    """Read off the exceptional pattern and check its six-row packing."""
    check(len(U)==4 and (S&T).bit_count()==2,'unexpected exception')
    a,b = bits(T&S)
    c,d = bits(T&~S)
    A,B,C,D = (u<<4 for u in (a,b,c,d))
    z = S & ~T & ~(A|B)
    Oa,Ob,Oc,Od = (set(O[u.bit_length()-1]) for u in (a,b,c,d))
    x = row_union(Oc) & ~T & ~(C|z)
    check(z.bit_count()==1 and x.bit_count()==1 and x>=256 and z>=256,
          'bad fresh points')
    check(Oa=={b|c|A|B,b|d|A|B} and Ob=={a|c|A|B,a|d|A|B},
          'bad crossing lists')
    check(Oc=={a|b|C|x,a|b|C|z} and Od=={a|b|D|x,a|b|D|z},
          'bad book lists')
    R = (a|b|C|x, a|b|D|z, a|A|B|z, a|c|d|A, a|b|c|B, b|d|A|B)
    known = [T,*U,*faces(S),*(q for o in O for q in o)]
    shadow = {f for q in known for f in faces(q)}
    check(pack(R) and all(q.bit_count()==4 and set(faces(q))<=shadow for q in R),
          'bad exceptional packing')
    forbidden = [*U,S]
    contacts = [[t for t in faces(q) if all(t&~v for v in forbidden)] for q in R]
    check(all(len(g)<=3 for g in contacts),'new support could contain a row')
    unions = [row_union(t) for g in combinations(contacts,3) for t in product(*g)]
    check(len(unions)==74 and all(x.bit_count()>=6 for x in unions),
          'unverified outside block')

def count(n,short,books):
    U = tuple(T ^ (1<<i) ^ (16<<i) for i in range(n))
    tally = [0]*7
    book_count = short+books
    for O in choices(U,short,books):
        tally[0] += 1
        v = row_union([*U, *(q for pair in O for q in pair)])
        dummy = 1<<v.bit_length()
        fresh = (v | dummy) & (-1 << (4+n))
        if assignment_hits(U,O,fresh) is None:
            continue
        tally[1] += 1
        families = assignment_hits(U,augmented(U,O,book_count),fresh)
        if families is None:
            continue
        tally[2] += 1
        for tests,k in (((True,True),3),((True,False),5),((False,True),6)):
            filt = [{S for S in hits if allowed(S,U,O,book_count,*tests)}
                    for hits in families]
            if not all(filt):
                continue
            if k==3:
                tally[3] += 1
            for A in simultaneous(filt,dummy):
                if k==3:
                    check(len(A)==1,'several independent obstructions')
                    exceptional(U,O,A[0])
                    tally[4] += 1
                else:
                    tally[k] += 1
    return tally

def main():
    print('owners short books lists raw augmented admissible exceptional no_closure no_book')
    total = [0]*7
    for n in range(2,5):
        for short in range((n if n<4 else 0)+1):
            for books in range(n-short+1):
                row = count(n,short,books)
                print(n,short,books,*row,flush=True)
                total = [x+y for x,y in zip(total,row)]
    print('sum',*total)
    check(total[4]>0 and total[5]>total[4] and total[6]>total[4],'failed controls')

if __name__ == '__main__':
    main()

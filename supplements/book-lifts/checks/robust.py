"""Small structural tests for robustness of book substitutions."""
from itertools import combinations, product
from collections import Counter
from flex import U, X, Y, profiles, touch

def bit(A):
    return sum(1<<j for j in A)

def structures(k=3,lower=4):
    for P,R,M in profiles(k):
        n=len(M)
        U0=(U,)+M
        S=set(U|X|Y)
        for v in M:S.update(v)
        for ds in product(*(sorted(v & (X if v in P else v) & (Y if v in R else v)) for v in M)):
            B=[v-{d} for v,d in zip(M,ds)]
            allowed=[]; widths=[]
            for b,v in zip(B,M):
                priv={t for t in (S-v) if all(u==v or not touch(b|{t},u) for u in U0)}
                pool={t for t in priv if not touch(b|{t},X) and not touch(b|{t},Y)}
                allowed.append(pool)
                widths.append(lower+len(pool)-len(priv))
            equal=[0]*n
            rect=[]
            for i,j in combinations(range(n),2):
                size=len(B[i]&B[j])
                if size==2:
                    equal[i]|=1<<j
                    equal[j]|=1<<i
                elif size==1:
                    a=bit(allowed[i]&B[j])
                    b=bit(allowed[j]&B[i])
                    if a and b:rect.append((i,j,a,b))
                elif size:raise AssertionError
            yield P,R,M,B,allowed,tuple(widths),tuple(equal),tuple(rect)

def greedy(widths,equal,rect):
    n=len(widths)
    # First remove any vertex with a protected choice no matter what the rest select.
    N=(1<<n)-1
    while N:
        bad=[0]*n
        for i,j,a,b in rect:
            if N>>i&1 and N>>j&1:
                bad[i]|=a
                bad[j]|=b
        for i in range(n):
            if N>>i&1 and widths[i]>(N&equal[i]).bit_count()+bad[i].bit_count():
                N^=1<<i
                break
        else:return N
    return 0

def orientation(widths,equal,rect,N):
    n=len(widths)
    blocked=[0]*n
    active=[(i,j,a,b) for i,j,a,b in rect if (N>>i&1) and (N>>j&1)]
    def back(l):
        if l==len(active):
            new=tuple(w-v.bit_count() if (N>>i&1) else 32 for i,(w,v) in enumerate(zip(widths,blocked)))
            return not greedy(new,equal,())
        i,j,a,b=active[l]
        if a&~blocked[i]==0 or b&~blocked[j]==0:return back(l+1)
        for h,x in ((i,a),(j,b)):
            old=blocked[h]
            val=old|x
            if val.bit_count()<widths[h]:
                blocked[h]=val
                if back(l+1):return True
                blocked[h]=old
        return False
    return back(0)


def exact():
    counts=Counter()
    for P,R,M in profiles(3):
        counts[len(M),'shapes']+=1
    for P,R,M,B,allowed,w,e,r in structures(3,4):
        k=len(M)
        counts[k,'bases']+=1
        g=greedy(w,e,r)
        if not g:continue
        counts[k,'extra']+=1
        if not orientation(w,e,r,g):raise RuntimeError('unsolved case')
    for k in range(7):
        print(k,*(counts[k,key] for key in ('shapes','bases','extra')))
    print('total',*(sum(counts[k,key] for k in range(7)) for key in ('shapes','bases','extra')))
if __name__=='__main__':exact()

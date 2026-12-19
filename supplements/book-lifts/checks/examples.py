"""Small exact checks and tests of the limits of the statements."""
from itertools import combinations
def check(test,msg):
    if not test:raise RuntimeError(msg)
def row(*args):
    v=frozenset(args)
    check(len(v)==len(args),'repetition')
    return v
def touch(x,y):return len(x&y)>=3
def packing(M):return all(not touch(x,y) for x,y in combinations(M,2))
def priv(M,F,u):return {x for x in F-M if {y for y in M if touch(x,y)}=={u}}
def lower():
    U,V,W,X,Y=[row(*map(int,x)) for x in ['0123','1245','1356','0124','0135']]
    M={U,V,W};F=M|{X,Y}
    P=row(2,4,5);Q=row(3,5,6)
    F|={P|{i} for i in (0,3,6)}|{Q|{i} for i in (0,2,4)}
    check(len(F)==11 and packing(M) and not any(packing(A) for A in combinations(F,4)),'packing size 3')
    for T,B in ((V,P),(W,Q)):
        A=priv(M,F,T)
        check(len(A)==3 and all(B<=x for x in A),'book')
    G={x for x in F if not P<=x and not Q<=x}
    check(G=={U,X,Y} and packing([X,Y]),'width three counterexample')
    print('width 3 fails, 11 rows, original packing 3, reduced packing 2 versus 1')
def chain():
    R=row(0,1,2,3);A=row(0,3,4,5)
    leaves={row(4,5,6+2*i,7+2*i) for i in range(9)}
    M={R,A}|leaves
    roots=row(0,1,2);child=row(0,3,4)
    bases={roots,child}|{u-{max(u)} for u in leaves}
    F=M|{roots|{t} for t in range(100,143)}
    F|={child|{t} for t in [1,2,*range(200,211)]}
    for v in leaves:F|={(v-{max(v)})|{t} for t in (0,3)}
    check(len(F)==85 and packing(M),'packing')
    check(len(bases)==len(M) and all(any(b<=x for b in bases) for x in F),'matching upper bound')
    H=set(F);P=set(M)
    def profile():
        return sorted(len(priv(P,H,u)) for u in P)
    check(profile()==[0]*9+[11,43],'initial')
    P.remove(R);H={t for t in H if not roots<=t}
    check(profile()==[0]*9+[13],'second layer')
    P.remove(A);H={t for t in H if not child<=t}
    check(profile()==[2]*9,'last layer')
    print('two layers, 85 rows, 11 packed, private counts 43 then 13, nine remaining counts 2')

def bounds():
    for k in range(8):
        H=12*3**k;L=15*3**k-2
        for slack in range(4):
            w=H-slack
            for b in range(4):
                limit=min(H-1,H//2+4+2*slack+b)
                for u in range(limit+1):
                    check(L-w+4+(2*(u+b)+2)//3>u,'internal')
                limit=min(H-1,H//2+2*slack+2*b)
                for u in range(limit+1):
                    r=limit-u
                    check(L-w+3+b+(u+1)//2>u+(r+1)//2,'external')
    for u in range(10):
        for r in range(10-u):
            check(5+(u+2)//2>u+(r+1)//2,'exception')
    # The unrefined numerical bound alone can miss strictness in this case.
    check(5+(2+1)//2==2+(7+1)//2,'exception control')
    print('eight depths, internal and external bounds, exceptional rounding control')
if __name__=='__main__':
    lower();chain();bounds()

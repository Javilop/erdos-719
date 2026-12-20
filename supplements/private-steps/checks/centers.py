"""A control for the center restriction in the two-pair calculation."""
from itertools import combinations
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def run():
    T = frozenset(range(4))
    def block(t,d,b,u,r,e,v,w):
        R = T-{t,d}
        U,V = R|{b,d},R|{u,t}
        W = R-{r}|{b,v,w}
        P,Q = R|{b,e},R|{u,e}
        Z = R-{r}|{b,v,e}
        D,C = R|{b,w},R-{r}|{b,v,d}
        return (U,V,W),(P,Q,Z,D,C),((Q,D,Z),(Q,D,C))
    A,X,L = block(0,1,4,5,2,6,8,7)
    B,Y,R = block(2,3,6,7,0,4,8,5)
    def independent(rows):
        return all(len(x & y) < 3 for x, y in combinations(rows, 2))
    def separate(a,b):
        return all(len(x & y) < 3 for x in a for y in b)
    assert independent(A+B)
    assert separate(A,Y) and separate(B,X)
    assert all(independent(p+(T,)) for p in L+R)
    assert not separate(L[0],R[0])
    assert not separate(L[1],R[0])
    assert not separate(L[0],R[1])
    print("Unrestricted centers can break both individual repairs")


if __name__ == "__main__":
    run()

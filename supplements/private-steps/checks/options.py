"""Finite witness checks for local lemmas in higher-rank positive-switch arguments."""
from itertools import product, permutations, combinations
from collections import Counter

def local(k):
    T=frozenset(range(k))
    r,i,j=range(3)
    y=k+3
    b=[k+s for s in range(3)]
    def touch(X,Y):return len(X&Y)>=k-1
    def avoid(X,*Z):return all(not touch(X,Y)for Y in Z)
    def ind(*Z):return all(not touch(X,Y)for X,Y in combinations(Z,2))
    def check(v,reason):
        if not v:raise ArithmeticError((k,reason))
    U=[T-{a}|{b[a]} for a in range(3)]
    extra=sorted({T}|{T-{a}|{b[c]} for a,c in permutations(range(3),2)}|
                 {T-{a,c}|{b[a],b[c]} for a,c in combinations(range(3),2)})
    def owners(X):return {s for s in range(3) if touch(X,U[s])}
    check(len(extra)==10,'pair geometry')
    for origin in range(3):
        check(sum(origin in owners(X)for X in extra)==7,'owner geometry')
    for top,both_variable in product((False,True),repeat=2):
        c=3 if both_variable else j
        z=y if both_variable else b[j]
        if top:
            Qi=T-{r,i}|{b[r],z}
            Pi=T-{r,i}|{b[i],z}
            if both_variable:
                Qj=T-{r,j}|{b[r],z}
                Pj=T-{r,j}|{b[j],z}
            else:
                Qj=T-{r,3}|{b[r],b[j]}
                Pj=T-{j,3}|{b[j],b[r]}
            inactive=T-{r}|{z}
            Yi=T-{i}|{b[r]}
            Yj=T-{j}|{b[r]} if both_variable else T-{r}|{b[j]}
            Bi=T-{r}|{b[i]}
            Bj=T-{r}|{b[j]}
        else:
            Qi=T-{r,c}|{b[r],b[i]}
            Pi=T-{i,c}|{b[i],b[r]}
            if both_variable:
                Qj=T-{r,c}|{b[r],b[j]}
                Pj=T-{j,c}|{b[j],b[r]}
            else:
                Qj=T-{r,j}|{b[r],y}
                Pj=T-{j,r}|{b[j],y}
            inactive=T-{c}|{b[r]}
            Yi=T-{r}|{b[i]}
            Yj=T-{r}|{b[j]} if both_variable else T-{j}|{b[r]}
            Bi=T-{i}|{b[r]}
            Bj=T-{j}|{b[r]}
        check(ind(Pi,Pj,T),'opposites compatible')
        check(owners(Qi)==owners(Qj)=={r} and owners(Pi)=={i}and owners(Pj)=={j},'privacy')
        check(touch(Qi,Qj)and touch(Pi,Qi)and touch(Pj,Qj),'contacts')
        check(avoid(Qi,Pj)and avoid(Qj,Pi),'only one contact')
        check(touch(Pi,inactive),'inactive paid')
        check([X for X in extra if owners(X)=={r,i} and not touch(X,Pi)]==[Yi],'first alternative')
        check([X for X in extra if owners(X)=={r,j} and not touch(X,Pj)]==[Yj],'second alternative')
        check(ind(Yi,Qj,Pi,U[j]),'gain by the first alternative')
        if not both_variable:
            check(touch(Yj,Pi),'other alternative blocked')
            continue
        check(ind(Yj,Qi,Pj,U[i]),'gain by the second alternative')
        check([X for X in extra if owners(X)=={r,i} and not touch(X,Qi)]==[Bi],'required B_i')
        check([X for X in extra if owners(X)=={r,j} and not touch(X,Qj)]==[Bj],'required B_j')
        check(ind(Qi,Bj,U[i]),'second step')
        check(touch(Qi,Pi),'loss at i')
        for X in extra:
            if i in owners(X) and avoid(X,Qi,Bj):
                check(owners(X)=={i,j},'new alternative with root')
                check(ind(X,Pi,Pj,U[r]),'gain using the leaves')
    return 4

def orientation(n):
    codes=list(permutations(range(n),3))
    def touch(a,b):
        x,y,z=a
        return b==(y,x,z) or b==(z,y,x)
    def neighbors(c):
        return [s for s in codes if s[0]==c[0] and sum(a==b for a,b in zip(s,c))==2]
    count=0
    for x,y,z in codes:
        for B,C in product(neighbors((y,x,z)),neighbors((z,y,x))):
            if touch(B,C):raise ArithmeticError((x,y,z,B,C))
            count+=1
    return count

if __name__=='__main__':
    print('local witness patterns',sum(local(k) for k in range(4,17)))
    print('three-owner controls',sum(orientation(n) for n in range(4,11)))

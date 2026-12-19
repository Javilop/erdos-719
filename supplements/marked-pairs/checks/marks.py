"""Small marking tests. Tournaments use bit j*(j-1)/2+i for i -> j when i < j."""
from collections import Counter
from itertools import combinations, permutations, product


def need(statement):
    if not statement:
        raise ArithmeticError("small marking check failed")


def arc(w,i,j):
    if i==j:
        raise ValueError("loop")
    if i>j:
        return 1-arc(w,j,i)
    return (w>>(j*(j-1)//2+i))&1


def word(vertices,edge):
    return sum(edge(vertices[i],vertices[j])<<(j*(j-1)//2+i)
               for j in range(len(vertices)) for i in range(j))


def orbit(w):
    return {word(p,lambda a,b:arc(w,a,b)) for p in permutations(range(5))}


def switched(w,root):
    flags=[arc(w,root,i) if i!=root else 0 for i in range(6)]
    return word([i for i in range(6) if i!=root],
                lambda i,j:arc(w,i,j)^flags[i]^flags[j])


def count(family):
    # For each isomorphism type with a marked first five, try all 32 extensions.
    counts=Counter()
    for w in (66,200):
        for bits in range(32):
            top=w+(bits<<10)
            marks=sum(word(p,lambda i,j:arc(top,i,j)) in family
                      for p in combinations(range(6),5))
            need(marks in (1,2))
            counts[marks]+=1
    return counts


def main():
    a,b=orbit(66),orbit(200)
    need(not a&b and len(a)==120 and len(b)==24)
    test=a|b
    c=count(test)
    print("five-set orbits",len(a),len(b))
    print("sixth point, passing once or twice",c[1],c[2])
    for w in (66,200):
        # Use sink 5. Switching at 5 gives the equivalent source form.
        for root in range(6):
            need(switched(w+(31<<10),root)==switched(w,root) in test)
    print("root changes",12)

    # A sixth colour 5 denotes infinity.
    design={frozenset((i,(i+1)%5,z)) for i in range(5) for z in (5,(i+3)%5)}
    need(len(design)==10)
    for points in combinations(range(6),4):
        need(sum(t.issubset(points) for t in design)==2)
    print("four-colour supports",15)
    for n in (4,5):
        histogram=Counter()
        for w in range(1<<(n*(n-1)//2)):
            def e(i,j):
                return 2*arc(w,i,j)-1
            histogram[sum(abs(e(i,j)*e(k,l)-e(i,k)*e(j,l)+e(i,l)*e(j,k))==3
                          for i,j,k,l in combinations(range(n),4))]+=1
        need(max(histogram)<=2)
        if n==4:
            need(histogram[1]==16)
        print("four-set test on",n,"points",*(histogram[i] for i in range(3)))
    for n in (7,8):
        def coherent(i,j,signs):
            return signs[i]^(1^((j-1)&1))==signs[j]^(1^(i&1))
        for nodes in combinations(range(n+1),3):
            for signs in product(range(2),repeat=3):
                d=dict(zip(nodes,signs))
                need(not all(coherent(i,j,d) for i,j in combinations(nodes,2)))
        print("alternating signs on",n,"points checked")
    # Negative controls for the cap and the choice of reference.
    try:
        count(test|orbit(0))
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("cap mutation accepted")
    need(any(switched(66,i) not in a for i in range(6)))
    print("two mutations rejected")


if __name__=="__main__":
    main()

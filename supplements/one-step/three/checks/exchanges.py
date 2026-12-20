"""Coordinate checks on the short exchanges. Python 3.8+."""
from itertools import combinations as choose, product
from collections import Counter
from requests import R, require, rows, hit, packing, owners, placements, name, show


def compare(M, P, given=()):
    if not packing(M) or not all(len(x) == 3 for x in M+P):
        return False
    if not all(x not in M and owners(x, M) == {i} for i, x in enumerate(P)):
        return False
    return all(owners(x, M) == set(idx) for x, idx in given)


def privates(M, u, extra=()):
    alphabet = R().union(*M, *extra, {"0"})
    for c in choose(sorted(alphabet), 3):
        q = R(c)
        if q not in M and owners(q, M) == {u}:
            yield q


def avoid(q, *others):
    return not any(hit(q, x) for x in others)


def testpack(M, positions, A):
    require(len(A) == len(positions)+1 and packing(A), ("exchange", show(A)))
    require(all(owners(x, M) <= set(positions) for x in A),
            ("outside", show(M), show(A)))


def variable():
    M = rows("abd aut dtw aez")
    P = rows("bde ute dwe twe")
    require(compare(M, P[:3], [(R("adt"), [0,1,2]), (R("abe"), [0,3]),
                              (R("aue"), [1,3]), (R("bdt"), [0,2]),
                              (R("udt"), [1,2])]), "variable setup")
    require(owners(P[3], M) == {2}, "variable second mark")
    A, B = rows("abe bdt twe"), rows("aue udt dwe")
    for S, I in ((A, {0,2,3}), (B, {1,2,3})):
        require(packing(S) and all(owners(x, M) <= I for x in S), "variable rows")
    allowed = [q for q in privates(M, 3) if not R("ae") <= q]
    left = {q for q in allowed if not avoid(q, *A)}
    right = {q for q in allowed if not avoid(q, *B)}
    require(left == set(rows("bez etz ewz")), "left obstruction")
    require(right == set(rows("euz dez ewz")), "right obstruction")
    require(left & right == {R("ewz")}, "both obstructions")
    print("variable", len(allowed), show(left), "/", show(right))


def opposite_b():
    for top in (False, True):
        v = "u" if top else "v"
        M, P = rows("abd aut b"+v+"w"), rows("abe aue b"+v+"e")
        D = R("abw")
        K = rows("bdu btu") if top else (P[2],)
        require(compare(M, P) and owners(D, M) == {0,2}, "opposite B")
        for Z in K:
            testpack(M, range(3), (R("adt"), P[1], D, Z))
        tally = Counter()
        for z in sorted(R().union(*M, *P, {"z"})):
            U = M+(R("dt"+z),)
            if not compare(U, P) or any(3 in owners(q, U) for q in (D, R("bd"+v))+K):
                continue
            for q in privates(U, 3, P):
                if not avoid(q, R("adt"), P[0], P[1]):
                    continue
                tally["options"] += 1
                if U[2].isdisjoint(U[3]) and hit(q, P[2]):
                    tally["disjoint"] += 1
                    continue
                chosen = [Z for Z in K if avoid(q, Z)]
                require(chosen and avoid(q, D), "auxiliary B")
                for Z in chosen:
                    testpack(U, range(4), (R("adt"), P[1], D, Z, q))
                tally["one"] += len(chosen) == 1
        require(tally["one"] > 0, "positive B control")
        print("opposite B", "top" if top else "path", *sorted(tally.items()))


def constrained():
    M, P = rows("abd aut dez"), rows("abe aue")
    for x, expected in (("adt", "bez dtz"), ("abt", "bez")):
        A = (R("bde"), P[1], R(x))
        require(compare(M, P, [(A[0],[0,2]), (A[2],[0,1])]) and packing(A),
                "constrained setup")
        blocked = set()
        for q in privates(M, 2):
            if R("de") <= q or hit(q, P[1]):
                continue
            if not avoid(q, *A):
                blocked.add(q)
            else:
                testpack(M, range(3), A+(q,))
        require(blocked == set(rows(expected)), "constrained options")
        print("constrained", x, show(blocked))


def isolated():
    M, P = rows("abd aut dtw dez tey"), rows("abe aue")
    I, J, X = rows("bde etu adt")
    require(compare(M, P, [(I,[0,3]), (J,[1,4]), (X,[0,1,2])]), "isolated setup")
    available = [[q for q in privates(M, i) if not g <= q and avoid(q, *P)]
                 for i, g in zip(range(2, 5), rows("dt de et"))]
    for W, obj, p, k in zip(available[1:], (I,J), (P[1],P[0]), (3,4)):
        for t, w in product(available[0], W):
            if not hit(t, w):
                testpack(M, (0,1,2,k), (t, w, obj, X, p))
    good = {(t,w,f) for t,w,f in product(*available) if hit(t,w) and hit(t,f)}
    require(good == {rows("dwy dzy eyw"), rows("twz ezw tyz")}, "isolated forced rows")
    testpack(M, range(5), rows("abe dyz dew twy adt etu"))
    print("isolated", *map(len, available), len(good))


def donors():
    tally = Counter()
    for f, r in placements(R("aub"), 2):
        M = rows("abd aut dez z"+f+r)
        P = rows("abe aue dzt z"+f+"t")
        X, I, Z = rows("adt bde ez"+r)
        if not compare(M, P, [(X,[0,1]),(I,[0,2]),(Z,[2,3])]):
            continue
        fixed = (I, X, P[1], P[3], Z)
        if r in "aub":
            tally["r="+r] += 1
        else:
            testpack(M, range(4), fixed)
            tally["double"] += 1
        for q in sorted(R().union(*M, {"Q"})):
            H = M+(R("e"+r+q),)
            if not compare(H, P, [(X,[0,1]),(I,[0,2]),(Z,[2,3,4])]):
                continue
            if q == "t":
                # The third owner has to be the existing owner of et.
                # In the ordinary node its paid base is er. In the marked
                # node the row is the A request of that owner with W.
                ordinary = R("eu"+r)
                marked = R("td"+r)
                require((H[4] & ordinary) <= Z, "ordinary paid base")
                require(hit(marked, P[2]) and avoid(Z, marked, P[2]), "marked A")
                tally["existing"] += 1
                continue
            require(r not in "aub" and q not in "aubdez", "third owner")
            for L in privates(H, 4):
                if not avoid(L, Z, P[2], P[3]):
                    continue
                if any(H[i].isdisjoint(H[4]) and hit(L, P[i]) for i in (0,1)):
                    tally["disjoint"] += 1
                    continue
                testpack(H, range(5), fixed+(L,))
                tally["triple"] += 1
    print("donor", *sorted(tally.items()))


def opposite_a():
    tally = Counter()
    for v, s in placements(R("ut"), 2):
        M = rows("abd aut dez z"+v+s)
        P = rows("abe aue bez z"+v+"b")
        X, Y, I = rows("adt zds bde".replace("s", s))
        for left, right in ((2,2), (3,3), (3,2)):
            placements_ok = [(I,[0,2]), (X,[0,1]), (Y,[2,3])]
            if not compare(M, P, placements_ok):
                continue
            if left == right == 2:
                if s != "t":
                    testpack(M, range(4), (I,X,Y,P[1],P[3]))
                    tally["DD"] += 1
                continue
            forced = [(R("abt"), [0,1]), (R("adu"), [0,1])]
            if right == 3:
                forced.extend([(R("ez"+s), [2,3]), (R("dvz".replace("v",v)), [2,3])])
                if v == "t" or s == "u":
                    continue
            if not compare(M, P, forced):
                continue
            if right == 3:
                testpack(M, range(4), (I,R("abt"),R("ez"+s),P[1],P[3]))
                tally["TT"] += 1
            elif v != "t":
                testpack(M, range(4), (I,R("abt"),Y,P[1],P[3]))
                tally["TD"] += 1
            else:
                H = M+rows("dtw")
                require(compare(H, P, forced+[(Y,[2,3]), (X,[0,1,4])]), "TD setup")
                possible = set()
                for q in privates(H, 4):
                    if not avoid(q, X, P[0], P[1]):
                        continue
                    if avoid(q, I, Y, P[3]):
                        testpack(H, range(5), (I,X,Y,P[1],P[3],q))
                    else:
                        possible.add(q)
                require(possible == {R("btw"),R("d"+s+"w")}, "TD options")
                U = H+rows("tey")
                testpack(U, (0,1,2,3,5), (R("adu"),R("aet"),I,P[3],Y,R("euy")))
                for q in possible:
                    z = R("dt"+s) if q == R("btw") else P[3]
                    testpack(U, (0,1,3,4,5), (P[0],R("adu"),R("aty"),R("euy"),q,z))
                tally["TD exceptional"] += 1
    print("opposite A", *sorted(tally.items()))


if __name__ == "__main__":
    variable()
    opposite_b()
    constrained()
    isolated()
    donors()
    opposite_a()

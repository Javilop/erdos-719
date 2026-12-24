#!/usr/bin/env python3
"""Independent finite tests for both covering criteria and the two-step condition."""
from collections import Counter
from itertools import combinations, product


def touch(u, v):
    return len(u & v) + 1 >= len(u)


def packing(M):
    return all(not touch(u, v) for u, v in combinations(M, 2))


def private(F, M, u):
    return {p for p in F-M if touch(p, u) and all(not touch(p, v) for v in M-{u})}


def neighbourhood(F, M, depth):
    current = {frozenset(M)}
    for _ in range(depth+1):
        next_states = set()
        for state in current:
            assert len(state) == len(M) and packing(state)
            yield state
            for u in state:
                for p in private(F, state, u):
                    next_states.add(state-{u} | {p})
        current = next_states


def tested(F, M, depth):
    return all(private(F, N, u) for N in neighbourhood(F, M, depth) for u in N)


def faces(u):
    return {u-{d} for d in u}


def covers(F, A, k, allowance):
    return (len(A) <= allowance and all(len(g) == k-1 for g in A)
            and all(any(g <= t for g in A) for t in F))


def relevant(P):
    return [(u, v) for u, v in combinations(P, 2)
            if len(u & v) + 2 == len(u) and touch(P[u], P[v])]


def test_triples():
    triples = [frozenset(t) for t in combinations(range(5), 3)]
    counts = Counter()
    for bits in product([False, True], repeat=len(triples)):
        F = {r for r, keep in zip(triples, bits) if keep}
        counts["families"] += 1
        # A packing of three triples on five points would need at least
        # six points by inclusion-exclusion. Also check this by enumeration.
        assert not any(packing(m) for m in combinations(F, 3))
        Ms = [m for m in combinations(F, 2) if packing(m)]
        if not Ms:
            Ms = [(u,) for u in F] or [()]
        for ordered in Ms:
            M = set(ordered)
            counts["maxima"] += 1
            opts = [private(F, M, u) for u in ordered]
            for selected in product(*([None, *s] for s in opts)):
                P = {u:p for u, p in zip(ordered, selected) if p is not None}
                D = M-set(P)
                edges = relevant(P)
                if any(P[u]-u == P[v]-v for u,v in edges):
                    counts["equal_tip_excluded"] += 1
                    continue
                counts["admissible"] += 1
                counts["exceptions"] += bool(D)
                counts["rich"] += any(len(s)>1 and u in P for u,s in zip(ordered,opts))
                counts["active_edge"] += bool(edges)
                ends = [u for e in edges for u in e]
                assert len(set(ends)) == len(ends)
                for directions in product([0,1], repeat=len(edges)):
                    buys = {u: u ^ p for u,p in P.items()}
                    for edge, flip in zip(edges, directions):
                        u, v = edge[flip], edge[1-flip]
                        assert u ^ P[u] <= v
                        added = P[v]-v
                        assert len(added)==1 and added <= u & P[u]
                        buys[u] = u-added
                        assert buys[v] == (u-P[u]) | added
                    A = set().union(*(faces(u) for u in D), buys.values(), (u&p for u,p in P.items()))
                    assert covers(F,A,3,2*len(M)+len(D))
                    counts["plans"] += 1
    assert counts["families"] == 1024
    assert all(counts[k] > 0 for k in ("active_edge","exceptions","rich"))
    assert counts["equal_tip_excluded"] == 0  # No sixth point for a common tip.
    print("Triples on five points", dict(sorted(counts.items())))
    u,v,p,q = rows("012 034 015 035")
    F,M = {u,v,p,q},{u,v}
    assert packing(M) and not any(packing(s) for s in combinations(F,3))
    assert private(F,M,u)=={p} and private(F,M,v)=={q}
    assert relevant({u:p,v:q}) and p-u==q-v
    print("Six-point common-tip contact excluded by the rank-three hypothesis")


def rows(text, pad=()):
    return [frozenset(map(int,t)) | frozenset(pad) for t in text.split()]


def rank_three_boundary():
    F = set(rows("012 013 034 045 025"))
    assert not any(packing(m) for m in combinations(F, 3))
    maxima = [set(m) for m in combinations(F, 2) if packing(m)]
    assert len(maxima) == 5
    for M in maxima:
        u, v = M
        p, = private(F, M, u)
        q, = private(F, M, v)
        assert tested(F, M, 2)
        assert relevant({u:p,v:q}) and p-u == q-v
        for a,b,x,y in [(u,v,p,q), (v,u,q,p)]:
            direction = ((a-b) & y) or ((a-b) & x)
            assert len(direction) == 1
    assert covers(F, set(rows("01 03 05")), 3, 3)
    u,p,q,v = rows("012 013 134 234")
    F, M = {u,p,q,v}, {u,v}
    assert packing(M) and not any(packing(m) for m in combinations(F, 3))
    assert private(F,M,u)=={p} and private(F,M,v)=={q}
    assert relevant({u:p,v:q}) and p-u != q-v
    assert not private(F,{p,v},v) and not tested(F,M,1)
    print("Both rank-three separations for a chosen maximum packing passed")


def rank_five():
    part = rows("0123 0345 1346 0124 0145 0146 0135 0136 0234 0346 1234 1345", [7])
    M0 = set(part[:3])
    F0 = set(part)
    assert not any(packing(s) for s in combinations(F0,4))
    assert tested(F0,M0,2)
    assert all(private(F0,M0,u) == {p} for u,p in zip(part[:3],part[3:6]))
    # A second component shares a tip only, so no contact crosses the two.
    def copy(u):
        return frozenset(4 if x==4 else x+10 for x in u)
    assert all(not touch(u,copy(v)) for u in F0 for v in F0)
    F = F0 | {copy(u) for u in F0}
    M = M0 | {copy(u) for u in M0}
    assert packing(M) and tested(F,M,2)
    assert all(len(private(F,M,u))==1 for u in M)
    P = {u:next(iter(private(F,M,u))) for u in M}
    assert len({P[u]-u for u in M}) < len(M)
    edges = relevant(P)
    assert len(edges) == 6 and all(P[u]-u != P[v]-v for u,v in edges)
    for u in M:
        neighbours = [v for v in M-{u} if touch(P[u],P[v])]
        assert len(neighbours)==len({P[v]-v for v in neighbours})==2
        I = {u,*neighbours}
        local = {t for t in F if all(not touch(t,w) for w in M-I)}
        assert len(local) == 12 and tested(local,I,2)
    for directions in product([0,1],repeat=len(edges)):
        labels = {u:set() for u in M}
        for e, side in zip(edges,directions):
            u,v = e[side],e[1-side]
            labels[u].update(P[v]-v)
        A = set()
        for u in M:
            assert len(labels[u]) <= 2
            J = set(sorted((u & P[u])-labels[u])[:2])
            assert len(J)==2
            A |= {u-{d} for d in u-J}
            A.add((u | P[u])-J)
        assert covers(F,A,5,4*len(M))
        z = frozenset(range(30,35))
        assert not private(F|{z},M|{z},z)
        assert covers(F|{z},A|faces(z),5,4*(len(M)+1)+1)
    print("Two rank-five components with a repeated tip, 64 orientations with and without an exception")


def separation():
    start = rows("0123 1345 2346 0124 0145 0246 1235 1236", [7])
    F, M = set(start),set(start[:3])
    assert packing(M) and not any(packing(s) for s in combinations(F,4))
    P = dict(zip(start[:3],start[3:6]))
    assert all(private(F,M,u)=={p} for u,p in P.items())
    u,v,w = start[:3]
    assert P[v]-v == P[w]-w != P[u]-u
    assert touch(P[u],P[v]) and touch(P[u],P[w])
    assert tested(F,M,1) and not tested(F,M,2)
    N = frozenset([P[u],start[6],w])
    assert N in set(neighbourhood(F,M,2)) and not private(F,N,w)
    print("Rank-five repeated neighbour label passes one step and fails two")



def mixed_peeling():
    # The centre has four different directions, exceeding its budget of two.
    # All four contacts have equal tips. One leaf also has a rich private list.
    H = frozenset(range(4))
    centre = H | {4}
    P = {centre:H | {5}}
    leaves = []
    for h in range(4):
        u = (H-{h}) | {6+2*h,7+2*h}
        leaves.append(u)
        P[u] = (H-{h}) | {5,6+2*h}
    M = set(P)
    F = M | set(P.values()) | {(H-{0})|{5,7}, (H-{0})|{4,7}}
    assert packing(M) and not any(packing(m) for m in combinations(F,len(M)+1))
    assert all(p in private(F,M,u) for u,p in P.items())
    assert len(private(F,M,leaves[0]))==2
    assert len(relevant(P))==4 and all(p-u == {5} for u,p in P.items())

    def labels(u, I):
        result = set()
        for v in I-{u}:
            if len(u & v) + 2 == 5 and touch(P[u],P[v]):
                result.update(((u-v) & P[v]) or ((u-v) & P[u]))
        return result

    assert len(labels(centre,M))==4
    for order in [leaves,leaves[::-1]]:
        I, A = set(M),set()
        for u in order+[centre]:
            L = labels(u,I)
            assert len(L) <= 2
            J = set(sorted((u & P[u])-L)[:2])
            A |= {u-{d} for d in u-J}
            A.add((u|P[u])-J)
            I.remove(u)
        assert not I and covers(F,A,5,4*len(M))
    print("Rank-five same-tip star with a rich leaf, four central labels, two deletion orders")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    test_triples()
    rank_three_boundary()
    rank_five()
    separation()
    mixed_peeling()

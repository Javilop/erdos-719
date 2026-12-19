"""Optional search for medium.cert. Python 3.10+ standard library.
Javi Lopez with OpenAI Codex (GPT-6). MIT license.

Use the checker for the list of graph pairs to treat, and for extending
each constructed witness by symmetry. The checker never calls this search.
"""
from functools import cache
from itertools import combinations
from medium import (ALL_GRAPHS, edges, interval, orbit, pending_graphs,
                    tested_patterns)
from verify import matching, row


def string(rows):
    return " ".join(sorted("".join(map(str, sorted(r))) for r in rows))


@cache
def choices(graph, t, size):
    free = sorted((e for e in graph if t not in e), key=sorted)
    return tuple(frozenset(J) for J in combinations(free, size) if matching(J))


@cache
def cover(graph):
    """Minimum vertex cover, by branching at the ends of the first edge."""
    if not graph:
        return frozenset()
    e = min(graph, key=sorted)
    return min((cover(frozenset(f for f in graph if u not in f)) | {u}
                for u in sorted(e)), key=len)


@cache
def subsets(points):
    return tuple(frozenset(X) for n in (3, 2, 4, 1, 0, 5, 6)
                 for X in combinations(points, n))


def selection(d, A, B):
    for total in range(6, 0, -1):
        for t in (*range(d), None):
            extra = int(t is not None)
            limit = 3 - extra
            for j in range(limit, -1, -1):
                k = total - 2*extra - j
                if k < 0 or k > limit:
                    continue
                for J in choices(A, t, j):
                    for K in choices(B, t, k):
                        if J.isdisjoint(K):
                            yield total, t, J, K


def search(d, h, first, second):
    px = tuple(range(h)) + tuple(range(6, 12-h))
    A = frozenset(row(px[i], px[j]) for i, j in edges(first))
    B = edges(second)
    D = frozenset(range(d))
    for slots, t, J, K in selection(d, A, B):
        S = frozenset().union(*J) | {t}
        T = frozenset().union(*K) | {t}
        mixed = D if t is not None else D & (S | T)
        U = frozenset(e for e in A - J - K if e & S)
        V = frozenset(e for e in B - J - K if e & T)
        for X in subsets(px):
            if len(X) > slots:
                continue
            additional = frozenset(e for e in U if X.isdisjoint(e))
            room = slots - len(X) - len(additional)
            if room < 0:
                continue
            for buy in (False, True):
                forced = frozenset() if buy else mixed - X
                if len(forced) + buy > room:
                    continue
                Y = forced | cover(frozenset(e for e in V - additional if forced.isdisjoint(e)))
                if len(Y) + buy > room:
                    continue
                P = {e | {8} for e in J} | {e | {9} for e in K}
                if t is not None:
                    P.add(row(8, 9, t))
                C = set(J | K | additional) | {row(8, i) for i in X} | {row(9, i) for i in Y}
                if buy:
                    C.add(row(8, 9))
                return f"{d}{h} {string(P)} / {string(C)}"
    raise ValueError(f"No witness for {d}, {h}, {first}, {second}")


def generate(d, h):
    todo = pending_graphs(d, h)
    for a in sorted(todo, reverse=True):
        while todo[a]:
            b = todo[a].bit_length() - 1
            line = search(d, h, a, b)
            pattern, = tested_patterns(d, h, [line])
            for i, j, k, l in set(orbit(pattern, d, h)):
                keep = ALL_GRAPHS ^ interval(k, l)
                for g in todo:
                    if todo[g] and g & i == i and not g & j:
                        todo[g] &= keep
            if todo[a] & (1 << b):
                raise ValueError("unmarked witness")
            print(line)


if __name__ == "__main__":
    for d in range(4, 7):
        for h in range(d, 7):
            generate(d, h)

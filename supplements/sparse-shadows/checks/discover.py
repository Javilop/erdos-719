"""Generate the order-seven certificates. Optional, independent of verify.py.
Javi Lopez with OpenAI Codex (GPT-6), 19 December 2026. MIT license.
Run with Python 3.10+ and redirect stdout to a text file.
"""
from functools import cache
from itertools import combinations


def edge(i, j):
    return (1 << i) | (1 << j)


def bits(mask):
    while mask:
        yield mask & -mask
        mask ^= mask & -mask


@cache
def subsets(mask, size):
    return tuple(map(sum, combinations(bits(mask), size)))


def matchings(edges, occupied=0):
    """Matchings avoiding the occupied mask. Return used vertices as a mask."""
    yield frozenset(), occupied
    for i, e in enumerate(edges):
        if not e & occupied:
            for matching, used in matchings(edges[i+1:], occupied | e):
                yield matching | {e}, used


# The variable graph B has 15 possible edges. One bit per graph.
VARIABLE = tuple(edge(i, j) for i, j in combinations(range(6), 2))
ALL = (1 << (1 << len(VARIABLE))) - 1
X, Y = 1 << 7, 1 << 8


@cache
def incidence(e):
    if e not in VARIABLE:
        return 0
    run = 1 << VARIABLE.index(e)
    return (ALL // ((1 << run) + 1)) << run


@cache
def required(edges):
    graphs = ALL
    for e in edges:
        graphs &= incidence(e)
    return graphs


@cache
def excluded(edges):
    graphs = ALL
    for e in edges:
        graphs &= ~incidence(e)
    return graphs


@cache
def residual(used, cover):
    return frozenset(e for e in VARIABLE if e & used and not e & cover)


def encode(rows):
    return " ".join(sorted("".join(str(b.bit_length()-1) for b in bits(e))
                           for e in rows))


def save(key, packing, cover):
    print(key, encode(packing), "/", encode(cover))


def one_centre(d):
    """Take a matching at y and lift a vertex cover."""
    uncovered = ALL
    neighbours = (1 << d) - 1
    for t in (0, *bits(neighbours)):
        for chosen, used in matchings(VARIABLE, t):
            count = len(chosen) + bool(t)
            if not count:
                continue
            present = required(chosen) & uncovered
            if not present:
                continue
            exposed = (neighbours & ~t) if t else (neighbours & used)
            matching = chosen | ({X | t} if t else set())
            for cover in subsets(63 | X, count):
                if not cover & X and exposed & ~cover:
                    continue
                touched = present & uncovered & excluded(residual(used, cover) - chosen)
                if touched:
                    save(str(d), {Y | e for e in matching},
                         matching | {Y | b for b in bits(cover)})
                    uncovered &= ~touched
    return uncovered


def two_centres(key, d, A, uncovered):
    """Enumerate a possible shared triple, then disjoint matchings at y and x."""
    neighbours = (1 << d) - 1
    points = 0
    for e in A:
        points |= e
    for t in (0, *bits(neighbours)):
        choices = sorted(matchings(tuple(sorted(A)), t), key=lambda p: -len(p[0]))
        for K, used_y in sorted(matchings(VARIABLE, t), key=lambda p: -len(p[0])):
            present = uncovered & required(K)
            if not present:
                continue
            tested = set()
            for J, used_x in choices:
                if J & K:
                    continue
                m = len(J) + len(K)
                if not m and not t:
                    continue
                # Internal cost 2 for each shared triple, 1 per matching edge
                # after paying the actual matching edges.
                budget = m + 2 * bool(t)
                shared = neighbours if t else neighbours & (used_x | used_y)
                residual_x = {e for e in A-J-K if e & used_x}
                packing = {X | e for e in J} | {Y | e for e in K}
                if t:
                    packing.add(X | Y | t)
                for k in range(min(points.bit_count(), budget) + 1):
                    for left in subsets(points, k):
                        extra = frozenset(e for e in residual_x if not e & left)
                        paid = J | K | extra
                        remaining = budget - k - len(extra)
                        for buy_xy in (True, False):
                            need = 0 if buy_xy else shared & ~left
                            slots = remaining - buy_xy
                            if slots < need.bit_count():
                                continue
                            signature = (need, slots, paid)
                            if signature in tested:
                                continue
                            tested.add(signature)
                            for other in subsets(63 & ~need, min(6, slots) - need.bit_count()):
                                right = other | need
                                forbidden = residual(used_y, right) - paid
                                touched = present & uncovered & excluded(forbidden)
                                if touched:
                                    cover = paid | {X | a for a in bits(left)}
                                    cover |= {Y | b for b in bits(right)}
                                    if buy_xy:
                                        cover |= {X | Y}
                                    save(key, packing, cover)
                                    uncovered &= ~touched
                                if not uncovered & present:
                                    break
                            if not uncovered & present:
                                break
                        if not uncovered & present:
                            break
                    if not uncovered & present:
                        break
                if not uncovered & present:
                    break
            if not uncovered:
                return


def main():
    for d in (3, 4, 5):
        after = one_centre(d)
        roles = {3: "io", 4: "nio", 5: "n"}[d]
        for role in roles:
            vertices = list(range(d)) + {"i": [d], "o": [6], "n": []}[role]
            for k in range(d//2 + 1):
                graph = frozenset(edge(i, j) for i, j in combinations(vertices, 2))
                graph -= {edge(2*i, 2*i+1) for i in range(k)}
                two_centres(f"{d}{role}{k}", d, graph, after)


if __name__ == "__main__":
    main()

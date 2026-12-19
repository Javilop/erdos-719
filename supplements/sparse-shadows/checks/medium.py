"""The two degree-seven centres. Python 3.10+ standard library.
Javi Lopez with OpenAI Codex (GPT-6). MIT license.

This file verifies local packings, constructs the induced intervals in sets of
triples, and proves coverage for every graph pair left by the stated rules.
The internal variable d denotes k from Sections 12 and 13.
It has no dependency on the program that found the certificates.
"""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
from verify import Failure, check, decode, labels, local, matching, pairs, row


# Sets of graphs on six labelled points are represented as bit strings.
# Position g is the graph with encoding g in binary.
POINTS = tuple(range(6))
EDGES = tuple(row(i, j) for i, j in combinations(POINTS, 2))
INDEX = {e:i for i, e in enumerate(EDGES)}
GRAPHS = range(1 << len(EDGES))
ALL_GRAPHS = (1 << len(GRAPHS)) - 1
BITS = tuple(1 << i for i in range(len(EDGES)))


def graph_code(G):
    return sum(BITS[INDEX[e]] for e in G)


def edges(g):
    return frozenset(e for e, b in zip(EDGES, BITS) if b & g)


def flag_table():
    """For each edge, mark the graphs that contain it."""
    block = [bytearray(len(GRAPHS)//8) for _ in EDGES]
    for g in GRAPHS:
        for i, b in enumerate(BITS):
            if g & b:
                block[i][g//8] |= 1 << (g % 8)
    return tuple(int.from_bytes(x, 'little') for x in block)


PRESENT = flag_table()


@cache
def interval(need, forbid):
    """Graphs containing the first edge set and disjoint from the second."""
    out = ALL_GRAPHS
    for bit, present in zip(BITS, PRESENT):
        if bit & need:
            out &= present
        if bit & forbid:
            out &= ALL_GRAPHS ^ present
    return out


@cache
def at_most(n):
    flags = bytearray(len(GRAPHS)//8)
    for g in GRAPHS:
        if g.bit_count() <= n:
            flags[g//8] |= 1 << (g % 8)
    return int.from_bytes(flags, "little")


@cache
def eligible(d):
    """Active seven-point links allowing no matching reduction.
    Vertex 6 has prescribed neighbourhood 0 through d-1.
    """
    required = frozenset(row(6, i) for i in range(d))
    possible = tuple(required) + EDGES
    available = ALL_GRAPHS
    for v in range(d, 6):
        incident = graph_code(e for e in EDGES if v in e)
        available &= ALL_GRAPHS ^ interval(0, incident)
    for n in range(1, 4):
        for chosen in combinations(possible, n):
            if not matching(chosen):
                continue
            ends = frozenset().union(*chosen)
            touched = frozenset(e for e in possible if e & ends) - set(chosen)
            need = graph_code(set(chosen) - required)
            for paid in combinations(range(7), n):
                forbidden = {e for e in touched if e.isdisjoint(paid)}
                if forbidden & required:
                    continue
                available &= ALL_GRAPHS ^ interval(need, graph_code(forbidden))
    return available


def symmetries(d, h):
    """Permutations preserving the three vertex classes on one side."""
    for p, q, r in product(permutations(range(d)), permutations(range(d, h)),
                           permutations(range(h, 6))):
        yield p + q + r


def representatives(d, h):
    """Take a representative of every orbit and check that all are reached."""
    valid = eligible(d)
    left = {g for g in GRAPHS if valid & (1 << g)}
    actions = [tuple(BITS[INDEX[row(p[u], p[v])]] for u, v in combinations(POINTS, 2))
               for p in symmetries(d, h)]
    while left:
        a = min(left)
        indices = [i for i, bit in enumerate(BITS) if a & bit]
        orbit = {sum(action[i] for i in indices) for action in actions}
        check(a in orbit and orbit <= left, "inconsistent orbit")
        left -= orbit
        yield a


# The following bounds use only the assumptions in the manuscript.
PERFECT = tuple(frozenset(P) for P in combinations(EDGES, 3) if matching(P))


def cut_graphs(A):
    """When h=6, the two links have the same six other points."""
    one = two = 0
    for v in POINTS:
        missing = graph_code(e for e in EDGES if v in e and e not in A)
        full = interval(missing, 0)
        two |= one & full
        one |= full
    disjoint = 0
    for J in PERFECT:
        if J <= A:
            for K in PERFECT:
                if J.isdisjoint(K):
                    disjoint |= interval(graph_code(K), 0)
    return two & disjoint


@cache
def degree_bound(v, neighbours):
    """A common point already has both centres as neighbours.
    At most five other neighbours are available.
    """
    possible = set(POINTS) - {v} - set(neighbours)
    first_excess = 6 - len(neighbours)
    check(first_excess >= 1, "too many neighbours already in one link")
    ok = ALL_GRAPHS
    for extra in combinations(sorted(possible), first_excess):
        need = graph_code(row(v, u) for u in extra)
        ok &= ALL_GRAPHS ^ interval(need, 0)
    return ok


def pending_graphs(d, h):
    """Use a representative on the side with at least as many edges."""
    pending = {}
    xpoints = tuple(range(h)) + tuple(range(6, 12-h))
    for a in representatives(d, h):
        A = edges(a)
        bs = eligible(d) & at_most(len(A))
        if h == 6:
            bs &= ALL_GRAPHS ^ cut_graphs(A)
        else:
            for i in range(h):
                neighbours = frozenset(xpoints[j] for j in POINTS if row(i, j) in A)
                bs &= degree_bound(i, neighbours)
        pending[a] = bs
    return pending


def tested_patterns(d, h, supplied=None):
    """Check each listed packing as a reduction for its whole interval."""
    filename = Path(__file__).with_name("medium.cert")
    xpoints = tuple(range(h)) + tuple(range(6, 12-h))
    mixed = {row(8, 9, i) for i in range(d)}
    optional_x = {e | {8} for e in pairs(xpoints)}
    optional_y = {e | {9} for e in pairs(POINTS)}
    optional = optional_x | optional_y
    lines = filename.read_text(encoding="ascii").splitlines() if supplied is None else supplied
    for line in lines:
        key, content = line.split(" ", 1)
        if key != str(d) + str(h):
            continue
        left, right = content.split(" / ")
        packing, cover = decode(left), decode(right)
        check(packing <= mixed | optional, "unknown packed triple")
        used = local(row(8, 9), mixed | packing, mixed | packing, packing, cover)
        excluded = {t for t in optional if labels(t) & used and not labels(t) & cover}
        available = mixed | (optional - excluded)
        local(row(8, 9), mixed | packing, available, packing, cover)
        yield tuple(frozenset(row(*(points.index(v) for v in t if v < 8))
                              for t in rows & part)
                    for part, points in ((optional_x, xpoints), (optional_y, POINTS))
                    for rows in (packing, excluded))


def orbit(pattern, d, h):
    """Extend the checked interval by relabelling and exchanging centres."""
    for p in symmetries(d, h):
        for other in permutations(range(h, 6)):
            q = p[:h] + other
            side = [graph_code(row(m[u], m[v]) for u, v in G)
                    for m, G in zip((p, p, q, q), pattern)]
            yield tuple(side)
            yield tuple(side[2:] + side[:2])


def verify_pair(d, h):
    pending = pending_graphs(d, h)
    total = sum(v.bit_count() for v in pending.values())
    count = 0
    for pattern in tested_patterns(d, h):
        count += 1
        for need_a, forbid_a, need_b, forbid_b in set(orbit(pattern, d, h)):
            mask = ALL_GRAPHS ^ interval(need_b, forbid_b)
            for a, available in pending.items():
                if available and need_a & a == need_a and not forbid_a & a:
                    pending[a] &= mask
    check(not any(pending.values()), f"remaining pair at {d},{h}")
    return len(pending), total, count


def seven_small():
    """A surviving order-seven link has a vertex of degree at least four."""
    for d in (2, 3):
        valid = eligible(d)
        for g in GRAPHS:
            if valid & (1 << g):
                G = edges(g)
                check(any(sum(v in e for e in G) + (v < d) >= 4 for v in POINTS),
                      "subcubic link")
    print("Subcubic check on both possible prescribed degrees passed.")


def nine_points():
    """Independently check the choices at the two type I points."""
    x, z, y, w = 6, 9, 7, 8
    B = row(1, 2, 3, 4)
    T = row(1, 2, 3)
    all_points = row(*range(1, 10))
    ambient = set(frozenset(t) for t in combinations(all_points, 3))
    ambient.update(e | {10} for e in pairs(row(1, 2, 3, 4, 5)))
    pay = pairs(row(1, 2, 3, 4, 5)) | pairs(row(6, 7, 8, 9))

    def factors(S):
        return [frozenset(J) for J in combinations(pairs(S), 2) if matching(J)]

    count = 0
    for C in (B, row(1, 2, 3, 5)):
        R = row(w, 5)
        R2 = row(y, 4 if C != B else 5)
        fixed = {row(y, a, b) for a in B for b in R}
        fixed |= {row(w, a, b) for a in C for b in R2}
        for P in factors(B):
            u = next(iter(next(e for e in P if 4 in e) - {4}))
            for J in factors(B):
                if J == P:
                    continue
                for K in factors(C):
                    if K & J or row(4, u) in K:
                        continue
                    forced = fixed | {e | {x} for e in J} | {e | {z} for e in K}
                    forced |= {e | {y} for e in P}
                    for v in T - {u}:
                        if row(5, v) in K:
                            continue
                        t = next(iter(T - {u, v}))
                        packed = {e | {x} for e in J} | {e | {z} for e in K}
                        packed |= {row(y, 4, u), row(y, 5, v), row(w, 4, 5), row(y, w, t)}
                        local(row(x, z, y, w), forced, ambient, packed, pay)
                        count += 1
    print("Nine-point labellings checked:", count)


def controls():
    """Reject alterations to the new proof steps."""
    def reject(task):
        try:
            task()
        except Failure:
            return
        raise Failure("medium-pair negative control accepted")
    tests = ["66 018 038 / 01 03 18 38",
             "44 048 / 04 89",
             "44 068 / 06 18",
             "44 068 / 68 08"]
    for entry in tests:
        d, h = map(int, entry[:2])
        reject(lambda: list(tested_patterns(d, h, [entry])))

    # A wrong choice of matching would leave edge 46 uncovered.
    graph = decode("01 02 13 24 35 36 45 46 15 26")
    wrong = decode("01 24 36")
    ends = set().union(*wrong)
    reject(lambda: check(all(e in wrong or e.isdisjoint(ends) or e & {2,3,5}
                             for e in graph), "altered matching"))
    print("Additional negative controls rejected:", len(tests) + 1)


def main():
    seven_small()
    nine_points()
    controls()
    source = (Path(__file__).resolve().parents[1] / "paper.tex").read_text(encoding="utf-8")
    table = source.split(r"\newsec{13}", 1)[1].split(r"\midrule", 1)[1].split(r"\bottomrule")[0]
    counts = [tuple(int(x.replace(",", "")) for x in line.split("&"))
              for line in table.split(r"\\") if line.strip()]
    calculated = []
    print("Two degree-seven centres. k, h, first-link orbits, pairs, certificates")
    for d in (4, 5, 6):
        for h in range(d, 7):
            calculated.append((d, h, *verify_pair(d, h)))
            print(*calculated[-1])
    check(counts == calculated, "medium-pair table")
    lines = Path(__file__).with_name("medium.cert").read_text(encoding="ascii").splitlines()
    check(len(lines) == sum(v[-1] for v in calculated), "unknown key in medium certificate")


if __name__ == "__main__":
    main()

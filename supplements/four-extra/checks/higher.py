"""Independent finite controls for Sections 9 through 14. Python 3.11+."""
from collections import Counter
from itertools import combinations as choose, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def subsets(seq):
    for j in range(len(seq) + 1):
        yield from choose(seq, j)


def sharp(k):
    if k >= 10:
        return [], [frozenset(range(k*i, k*(i+1))) for i in range(4)]
    blocks, rows = [], []
    for first in ([0, 20] if k == 5 else [0]):
        Q = frozenset(range(first, first+k+1))
        blocks.append(Q)
        edges = [(i, i+1) for i in range(first, first+k, 2)]
        if (k+1) % 2:
            edges.append((first, first+k))
        for pair in choose(sorted(Q), 2):
            if len(edges) == (3 if k == 5 else 5):
                break
            if pair not in edges:
                edges.append(pair)
        for i, pair in enumerate(edges):
            rows.append((Q-set(pair)) | {first+k+1+i})
    return blocks, rows


def excess(k, blocks, rows):
    assert all(len(f) == k for f in rows)
    assert all(len(B) == k+1 for B in blocks)
    assert all(len(u & v) < k-1 for L in (blocks, rows) for u, v in choose(L, 2))
    assert not any(f <= B for f in rows for B in blocks)
    def allows(P, B):
        return any(all(len(f & (B-{x})) < k-1 for f in P) for x in B)
    return max(len(P) + sum(allows(P, B) for B in blocks) - len(blocks)
               for P in subsets(rows))


def test_edges():
    counts = []
    for n in range(6, 11):
        Q = frozenset(range(n))
        E = list(map(frozenset, choose(Q, 2)))
        cnt = 0
        for A in choose(E, 4):
            if Q != frozenset().union(*A):
                continue
            cnt += 1
            near = sum(bool(a & b) for a, b in choose(A, 2))
            assert near <= (3 if n == 6 else 1)
            assert sum(Q == frozenset().union(*P) for P in choose(A, 3)) <= 1
        counts.append(cnt)
    assert counts == [330, 315, 105, 0, 0]
    print("Covers by four different edges on orders 6 to 10", counts)


def systems():
    triples = [sum(1 << x for x in t) for t in choose(range(7), 3)]
    def visit(lines, options, open_pairs):
        if not open_pairs:
            yield lines
        for i, f in enumerate(options):
            tail = [g for g in options[i+1:] if (f & g).bit_count() < 2]
            yield from visit(lines + [f], tail, [p for p in open_pairs if f & p])
    # A five-set without a line is equivalent to a pair meeting every line.
    pairs = [(1 << a) | (1 << b) for a, b in choose(range(7), 2)]
    yield from visit([], triples, pairs)


def test_seven():
    counts = Counter()
    patterns = 0
    for lines in systems():
        counts[len(lines)] += 1
        degree = [sum(1 for L in lines if (L >> i) & 1) for i in range(7)]
        assert max(degree) == 3
        disjoint = [(a, b) for a, b in choose(lines, 2) if not a & b]
        if disjoint:
            assert len(lines) == 5 and len(disjoint) == 1
            a, b = disjoint[0]
            f = 127 ^ (a | b)
            assert degree[f.bit_length()-1] == 3
            assert all((L & f) and (L & a).bit_count() == (L & b).bit_count() == 1
                       for L in lines if L not in (a, b))
            continue
        assert len(lines) >= 6
        # S specifies all rows using one point. T consists of lines whose
        # supports use it. If a line is outside T, its tips are unrestricted.
        for S in range(1, 128):
            for T in subsets([L for L in lines if (L & S).bit_count() == 2]):
                if any((a & b) & ~S for a, b in choose(T, 2)):
                    continue
                patterns += 1
                assert len(T) <= min(3, S.bit_count())
    assert counts == {5: 420, 6: 210, 7: 30}
    print("Linear systems on seven rows by number of lines", sorted(counts.items()))
    print("Admissible single-point patterns in the intersecting case", patterns)
    # Disjoint transversals, Section 12. For each of the three support
    # indices, t and u split. The three r_j have one transversal each.
    def valid(bits, upto):
        return all(len({bits[j] for j in range(3) if j != i}) == 2
                   for i in range(upto))
    opts = list(product((0, 1), repeat=3))
    assert not any(valid(a, 3) for a in opts)
    assert sum(valid(a, 2) for a in opts) == 2
    print("Assignments to opposite sides with all three tests and with two", 0, 2)


def main():
    test_edges()
    test_seven()
    for k in range(5, 33):
        blocks, rows = sharp(k)
        assert len(rows) == (6 if k == 5 else 5 if k < 10 else 4)
        assert excess(k, blocks, rows) == 4
        if k <= 9:
            assert excess(k, blocks[1:], rows) == 5
    print("Sharpness in ranks 5 through 32 and five missing-block controls passed")
    for k in range(5, 10001):
        c = (k+2)//2
        assert 5*(k-1-c) >= k-1
    assert min(24-d - 5*(6-d) for d in (2, 3, 4)) == 2
    print("Arithmetic checked in ranks 5 through 10000")


if __name__ == "__main__":
    main()

"""Pairings in Section 20A. Javi Lopez with OpenAI Codex (GPT-6). MIT. Python 3.10+."""
from collections import Counter
from itertools import combinations, product
from pieces import check


def order(rows, root):
    seen = [root]
    rest = [t for t in rows if t != root]
    for r in seen:
        seen.extend(t for t in rest if len(r & t) == 2)
        rest = [t for t in rest if len(r & t) != 2]
    return [] if rest else seen


def edge(x, y):
    return frozenset((x, y))


def reach(edges, start):
    out = {start}
    while True:
        old = len(out)
        for e in edges:
            if e & out:
                out.update(e)
        if len(out) == old:
            return out


def forest(edges):
    used = set()
    for e in edges:
        if len(e) != 2:
            return False
        x, y = sorted(e)
        if x in reach(used, y):
            return False
        used.add(e)
    return True


def valid(rows, edges):
    return forest(edges) and all(any(e <= r and r - e in edges for e in edges) for r in rows)


def place(rows, root, pair):
    seq = order(rows, root)
    check(seq and pair <= root and len(pair) == 2, 'invalid prescribed pair')
    edges = {pair, root - pair}
    points = set(root)
    for i, row in enumerate(seq[1:], 1):
        p = next(row & t for t in seq[:i] if len(row & t) == 2)
        q = row - p
        if p in edges:
            edges.add(q)
        else:
            a, b = sorted(p)
            x, y = sorted(q, key=lambda x: (x not in points, x))
            if a in reach(edges, x):
                a, b = b, a
            edges.update((edge(x, a), edge(y, b)))
        points.update(row)
    check(valid(rows, edges), 'prescribed construction')
    return edges


def assign(rows):
    """Input is a connected list of distinct packed frozensets on integer points."""
    check(rows and all(len(r) == 4 for r in rows), 'invalid rows')
    check(all(len(r & s) <= 2 for r, s in combinations(rows, 2)), 'not packed')
    check(order(rows, rows[0]), 'not connected')
    freq = Counter(v for r in rows for v in r)
    check(len(freq) >= 2 * len(rows), 'too few points for the criterion')
    if len(freq) > 2 * len(rows):
        return place(rows, rows[0], frozenset(sorted(rows[0])[:2]))
    for r in rows:
        new = {x for x in r if freq[x] == 1}
        if not new:
            continue
        rest = [t for t in rows if t != r]
        if not order(rest, rest[0]):
            continue
        parent = next(t for t in rest if len(r & t) == 2)
        p = r & parent
        if len(new) == 1:
            return place(rest, parent, p) | {r - p}
        a, b = sorted(p)
        x, y = sorted(new)
        return assign(rest) | {edge(a, x), edge(b, y)}
    return {r & t for r, t in combinations(rows, 2) if len(r & t) == 2}


def main():
    first = frozenset(range(4))
    pool = [frozenset(c) for c in combinations(range(8), 4) if len(first.intersection(c)) <= 2]
    counts = Counter()
    for extra in combinations(pool, 3):
        if any(len(r & t) > 2 for r, t in combinations(extra, 2)):
            continue
        rows = [first, *extra]
        if len(first.union(*extra)) != 8 or not order(rows, first):
            continue
        witness = assign(rows)
        check(valid(rows, witness), 'four-row construction')
        counts[len(witness)] += 1
    print('Four connected rows on eight points with first row fixed, tests and forest sizes',
          sum(counts.values()), sorted(counts.items()))
    example = [frozenset(map(int, s)) for s in ('0136', '0246', '1256', '3456')]

    def choices(r):
        a, b, c, d = sorted(r)
        for x in (b, c, d):
            p = edge(a, x)
            yield {p, r - p}

    candidates = [set.union(*z) for z in product(*(choices(r) for r in example))]
    check(len(candidates) == 81 and all(not forest(e) for e in candidates),
          'seven-point example')
    print('Seven-point example, all 81 choices contain a cycle')


if __name__ == '__main__':
    main()

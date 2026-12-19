"""Finite checks for Expansion and reciprocal contacts in products of four-sets.

Javi Lopez, with OpenAI Codex (GPT-6). Python 3.10+ and the standard library only.
"""
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import re

BASE = Path(__file__).resolve().parents[1]
F = frozenset
N4 = range(4)
PAIRS = tuple(map(F, combinations(N4, 2)))


def need(condition, reason):
    if not condition:
        raise AssertionError(reason)


def touch(x, y):
    return len(x & y) >= 3


def packing(rows):
    return not any(touch(a, b) for a, b in combinations(rows, 2))


def representatives(rows, e):
    return len(rows) == len(e) and all(
        len(x) == 2 and x <= u for u, x in zip(rows, e)
    ) and len(F().union(*e)) == 2 * len(e)


def reciprocal(rows, e):
    return [(i, j) for i, j in combinations(range(len(rows)), 2)
            if rows[i] & e[j] and rows[j] & e[i]]


def condition(rows, e):
    return representatives(rows, e) and not reciprocal(rows, e)


def from_columns(cols):
    return tuple(F(i for i, col in enumerate(cols) if j in col) for j in N4)


def canonical(rows):
    cols = [tuple(i for i in N4 if x in rows[i]) for x in F().union(*rows)]
    return min(tuple(sorted(sum(1 << p[i] for i in col) for col in cols))
               for p in permutations(N4))


def support_types():
    """Enumerate all incidence types of four singles, with any union size."""
    triples = tuple(map(F, combinations(N4, 3)))
    seen = set()
    for common in range(3):
        for mult in product(range(3 - common), repeat=4):
            # All permutations of triple supports come from row permutations.
            if list(mult) != sorted(mult):
                continue
            high = [F(N4)] * common
            for col, n in zip(triples, mult):
                high += [col] * n
            limits = [2 - sum(p <= col for col in high) for p in PAIRS]
            for counts in product(*(range(1 + h) for h in limits)):
                cols = high.copy()
                for col, n in zip(PAIRS, counts):
                    cols += [col] * n
                private = [4 - sum(i in col for col in cols) for i in N4]
                if min(private) < 0:
                    continue
                cols += [F([i]) for i in N4 for _ in range(private[i])]
                rows = from_columns(cols)
                key = canonical(rows)
                if key not in seen:
                    seen.add(key)
                    yield rows, private


def table(negative=None):
    """Read both printed and formal choices and compare to enumeration."""
    records = []
    for line in (BASE / 'paper.tex').read_text(encoding='utf-8').splitlines():
        if not re.match(r'^[234] & ', line):
            continue
        n, p, ell, u, e = (s.strip() for s in line.split('&'))
        u = tuple(re.findall(r'\d{4}', u))
        e = tuple(re.findall(r'\d{2}', e))
        cols = [F([i]) for i in range(int(n))]
        cols += [c for c, m in zip(PAIRS, map(int, ell)) for _ in range(m)]
        cols += [F(map(int, c)) for c in re.findall(r'\d+', p)]
        rows = tuple(F(map(int, w)) for w in u)
        choices = tuple(F(map(int, w)) for w in e)
        need(rows == from_columns(cols) and packing(rows), 'incidence columns')
        if negative == 'representative' and not records:
            choices = (F([2, 3]), *choices[1:])
        need(condition(rows, choices), 'representative')
        records.append((canonical(rows), tuple(zip(u, e))))
    actual = [key for key, _ in records]
    if negative == 'types':
        actual.pop()
    generated = [(rows, p) for rows, p in support_types()]
    expected = [canonical(rows) for rows, p in generated
                if len(F().union(*rows)) == 9 and max(p) <= 1]
    need(len(actual) == len(expected) == 9 and set(actual) == set(expected), 'types')
    lean = (BASE / 'lean' / 'Intervals.lean').read_text(encoding='utf-8')
    ids = re.findall(r'\(\[([0-9,]+)\],\[([0-9,]+)\]\)', lean)
    if negative == 'Lean table':
        ids.pop()
    need([(a.replace(',', ''), b.replace(',', '')) for a, b in ids] ==
         [pair for _, rec in records for pair in rec], 'Lean table')
    return len(generated), len(expected)


def peel(rows):
    live = set(range(len(rows)))
    chosen = {}
    while live:
        for i in sorted(live):
            own = rows[i] - F().union(*(rows[j] for j in live if i != j))
            if len(own) >= 2:
                chosen[i] = F(sorted(own)[:2])
                live.remove(i)
                break
        else:
            break
    return chosen, live


def cubic(rows, chosen, live):
    """Construct a representative at each vertex by a directed cycle and trees."""
    if not live:
        return
    edges = {(i, j): rows[i] & rows[j] for i, j in combinations(sorted(live), 2)
             if rows[i] & rows[j]}
    mates = {}
    for (i, j), labels in edges.items():
        if len(labels) == 2:
            mates[i] = mates[j] = i
    graph = {mates.get(i, i): [] for i in live}
    for (i, j), labels in edges.items():
        if len(labels) != 1:
            continue
        label = next(iter(labels))
        for a, b in ((i, j), (j, i)):
            graph[mates.get(a, a)].append((mates.get(b, b), a, label))
    need(all(len(nb) >= 2 for nb in graph.values()), 'contraction degree')
    # A nonbacktracking walk finds a cycle. Orient it, then use edges outwards.
    reached = set()
    entry = {}
    while len(reached) < len(graph):
        x = min(set(graph) - reached)
        path, labels = [], []
        while x not in path:
            path.append(x)
            y, _, label = next(edge for edge in graph[x]
                               if not labels or edge[2] != labels[-1])
            labels.append(label)
            x = y
        start = path.index(x)
        for k in range(start, len(path)):
            y = path[k]
            label = labels[-1] if k == start else labels[k-1]
            vertex = next(a for _, a, b in graph[y] if b == label)
            entry[vertex] = label
            reached.add(y)
        while True:
            moves = [(y, label) for x in reached for y, _, label in graph[x]
                     if y not in reached]
            if not moves:
                break
            y, label = min(moves)
            vertex = next(a for _, a, b in graph[y] if b == label)
            entry[vertex] = label
            reached.add(y)
    for (i, j), labels in edges.items():
        if len(labels) == 2:
            need(i in entry or j in entry, 'lift')
            entry[j if i in entry else i] = min(labels)
    for i in live:
        private = rows[i] - F().union(*(rows[j] for j in live if i != j))
        need(len(private) == 1, 'one private point')
        chosen[i] = private | F([entry[i]])


def expansion(negative=None):
    def run(rows):
        choices, live = peel(rows)
        cubic(rows, choices, live)
        if negative == 'expansion':
            choices[0] = F()
        need(condition(rows, tuple(choices[i] for i in range(len(rows)))), 'expansion')
        return bool(live)
    cases = rest = 0
    for rows, _ in support_types():
        if all(2 * len(F().union(*sub)) >= 5 * size
               for size in range(1, 5) for sub in combinations(rows, size)):
            cases += 1
            rest += run(rows)
    rng = Random(719)
    samples = 0
    for n in (4, 6, 8, 10, 16, 20, 32, 48):
        for _ in range(12):
            # A simple cycle plus a perfect matching is cubic.
            vertices = list(range(n))
            rng.shuffle(vertices)
            edges = [(i, (i+1) % n) for i in range(n)]
            edges += list(zip(vertices[::2], vertices[1::2]))
            rows = [{i} for i in range(n)]
            for a, (i, j) in enumerate(edges, n):
                rows[i].add(a)
                rows[j].add(a)
            need(run(tuple(map(F, rows))), 'cubic sample')
            samples += 1
    return cases, rest, samples


def chained(k):
    edges = [(0, 1)] * 2 + [(2, 3)] * 2
    n = 4
    for u, v in product((0, 1), (2, 3)):
        for _ in range(k):
            edges.extend([(u, n), (n, n+1), (n, n+1)])
            u = n + 1
            n += 2
        edges.append((u, v))
    rows = [set() for _ in range(n)]
    for label, (a, b) in enumerate(edges):
        rows[a].add(label)
        rows[b].add(label)
    for a in range(4, n):
        rows[a].add(len(edges) + a - 4)
    return tuple(map(F, rows))


def feasible(rows):
    """Branch on the owner with fewest remaining allowed two-sets."""
    choices = tuple(tuple(map(F, combinations(sorted(r), 2))) for r in rows)

    @lru_cache(None)
    def search(left):
        if not left:
            return True
        i, allowed = min(left, key=lambda x: len(x[1]))
        for e in allowed:
            next_left = tuple((j, tuple(d for d in poss if not d & rows[i]))
                              if e & rows[j] else (j, poss)
                              for j, poss in left if j != i)
            if all(p for _, p in next_left) and search(next_left):
                return True
        return False

    return search(tuple(enumerate(choices)))


def sharpness(negative=None):
    rows = chained(1)
    if negative == 'sharpness':
        rows = rows[:2]
    need(not feasible(rows), 'sharpness')
    checked = 0
    for size in range(1, len(rows) + 1):
        for sub in combinations(rows, size):
            checked += 1
            need(len(F().union(*sub)) >= 2 * size, 'chain expansion')
    for k in [1, 2, 3, 10]:
        rows = chained(k)
        need(packing(rows) and all(len(r) == 4 for r in rows), 'chain packing')
        need(len(rows) == 4 + 8*k and len(F().union(*rows)) == 8 + 20*k,
             'chain size')
    return checked


def cycles(negative=None):
    count = 0
    for n in range(3, 10):
        e = tuple(F([2*i, 2*i+1]) for i in range(n))
        for bits in product(range(2), repeat=n):
            # Neighbor i+1 uses point 0 of e_i and i-1 uses the indicated bit.
            rows = tuple(e[i] | F([2*((i-1) % n), 2*((i+1) % n) + bits[(i+1) % n]])
                         for i in range(n))
            if not packing(rows):
                continue
            new = tuple(rows[i] - rows[(i+1) % n] for i in range(n))
            if negative == 'cycles':
                new = e
            need(representatives(rows, new), 'cycle representatives')
            pairs = reciprocal(rows, new)
            need(all(n == 4 and j - i == 2 for i, j in pairs), 'cycles')
            count += 1
    return count


def intervals(negative=None):
    runs = 0
    for n in range(7):
        for flags in product(range(4), repeat=n):
            # 1 forbids left, 2 forbids right, 3 forbids both.
            def allowed(word):
                return all(not (flags[i] & d) for i, d in enumerate(word)) and \
                    (2, 1) not in zip(word, word[1:])
            brute = any(allowed(w) for w in product((1, 2), repeat=n))
            by_cut = any(allowed((1,)*q + (2,)*(n-q)) for q in range(n+1))
            bad = [(j, i) for j in range(n) for i in range(j+1)
                   if flags[i] & 1 and flags[j] & 2]
            need(brute == by_cut == (not bad), 'cut')
            last = -1
            greedy = 0
            for j, i in bad:
                if i > last:
                    greedy += 1
                    last = j
            # Dynamic program with state equal to the last assignment,
            # or 0 for deletion. This does not search by intervals.
            costs = {0: 0}
            for f in flags:
                new = {0: 1 + min(costs.values())}
                if not f & 1:
                    new[1] = min(v for d, v in costs.items() if d != 2)
                if not f & 2:
                    new[2] = min(costs.values())
                costs = new
            if negative == 'intervals' and bad:
                greedy -= 1
            need(greedy == min(costs.values()), 'intervals')
            runs += 1
    return runs


def maxima(family):
    """Enumerate all maximum packings via independent sets of the contact graph."""
    rows = tuple(sorted(family, key=lambda r: tuple(sorted(r))))
    adj = [sum(1 << j for j, t in enumerate(rows) if touch(r, t)) for r in rows]

    @lru_cache(None)
    def search(mask):
        if not mask:
            return 0, (0,)
        bit = mask & -mask
        i = bit.bit_length() - 1
        skip, left = search(mask ^ bit)
        use, right = search(mask & ~adj[i])
        use += 1
        best = max(skip, use)
        return best, ((left if skip == best else ()) +
                      (tuple(m | bit for m in right) if use == best else ()))

    m, all_masks = search((1 << len(rows)) - 1)
    return m, [F(r for i, r in enumerate(rows) if mask >> i & 1) for mask in all_masks]


def assignments(family, singles, e, groups):
    need(representatives(singles, e), 'input representatives')
    positions = [F([r]) for r in singles] + list(groups)
    need(all(g <= family for g in positions) and
         all(not touch(r, t) for g, h in combinations(positions, 2)
             for r, t in product(g, h)), 'input product')
    need(all(len(g) == 2 and touch(*g) for g in groups), 'input paired groups')
    initial = {u - {c} for u, pair in zip(singles, e) for c in pair}
    pending = {t for t in family if not any(f <= t for f in initial) and
               not any(all(touch(x, t) for x in g) for g in groups)}
    rows = sorted(pending, key=lambda t: tuple(sorted(t)))
    possible = {t: tuple(i for i, u in enumerate(singles) if touch(t, u)) for t in rows}
    need(all(1 <= len(owners) <= 2 for owners in possible.values()), 'ownership')

    def compatible(r, t):
        return touch(r, t) or any(touch(r, x) and touch(t, y)
                                  for g in groups for x, y in permutations(g))

    def works(choice):
        return all(choice[i] != choice[j] or compatible(rows[i], rows[j])
                   for i, j in combinations(range(len(rows)), 2))
    result = [dict(zip(rows, c)) for c in product(*(possible[r] for r in rows)) if works(c)]
    return possible, result


def examples(negative=None):
    total = reps = 0
    for k in (2, 3):
        base = F(N4)
        u = tuple(base - {i} | {4+i} for i in N4)
        star = {base - {0, i} | {4, 4+i} for i in range(1, 4)}
        if negative == 'separation':
            star.remove(base - {0, 1} | {4, 5})
        z = F(range(8, 8+2*k))
        added = {F([1, 2, i, j]) for i, j in combinations(z | {4}, 2)}
        family = F(u) | star | added
        m, packings = maxima(family)
        total += len(packings)
        need(m == k+4 and len(packings) == {2: 3, 3: 15}[k], 'maximum size')
        for pack in packings:
            need(F(u) <= pack and all(len(t & z) == 2 for t in pack - F(u)), 'fixed four')
            need(all(sum(touch(t, r) for r in pack) >= 2 for t in family - pack),
                 'no private replacement')
            extra = tuple(sorted(pack - F(u), key=lambda t: tuple(sorted(t))))
            singles = u + extra
            for perm in permutations(N4):
                if any(i == perm[i] for i in N4):
                    continue
                e = tuple(F([4+i, perm[i]]) for i in N4) + tuple(t & z for t in extra)
                possible, valid = assignments(family, singles, e, ())
                need(possible and all(len(o) == 2 for o in possible.values()), 'separation')
                need(valid, 'assignment')
                reps += 1
    return total, reps


def witnesses(negative=None):
    # Digits are point names. With the first pair, X and T have a witness.
    # With the second, only T and S have one. Both products are maximum.
    row = lambda text: F(map(int, text))
    U, V, X = map(row, ('0123', '0145', '0124'))
    e = tuple(map(row, ('02', '14')))
    counts = []
    for t, s, p, q in [('0236', '1457', '0248', '0268'),
                       ('0235', '1456', '0256', '1256')]:
        T, S, P, Q = map(row, (t, s, p, q))
        family = F([U, V, X, T, S, P, Q])
        need(maxima(family)[0] == 3, 'witness maximum')
        _, valid = assignments(family, (U, V), e, (F([P, Q]),))
        counts.append(len(valid))
        if valid:
            need(valid[0][X] == 0, 'direction')
    need(counts == ([1, 1] if negative == 'witnesses' else [1, 0]), 'witnesses')
    return tuple(counts)


def group_geometry(negative=None):
    """Independently enumerate the additional pairs of Section 7.2."""
    # Labels in Lean order, with z the sole possible new point.
    i, j, u, v, w, a, b, z = range(8)
    row = lambda *x: F(x)
    U, V = row(i, j, u, a), row(i, j, v, b)
    H = row(u, v, w)
    A, C = row(j, u, a, v), row(i, u, a, w)
    B, D = row(j, v, b, w), row(i, v, b, u)
    need(packing([A, C, B, D]), 'four rows')
    rows = (F(r) for r in combinations(range(8), 4))
    ends = [r for r in rows if not any(touch(r, t) for t in (U, V, H | {i}, H | {j}))]
    actual, alt = set(), set()
    for p, q in combinations(ends, 2):
        if not touch(p, q) or any(touch(p, t) and touch(q, t) for t in (A, C, B, D)):
            continue
        def opposite(x, y):
            return (touch(p, x) and touch(q, y)) or (touch(p, y) and touch(q, x))
        if not any(opposite(x, y) for x, y in product([A, C], [B, D])):
            continue
        pair = (p & q, p ^ q)
        actual.add(pair)
        if opposite(A, C) or opposite(B, D):
            alt.add(pair)
    middle = {(row(v, b, a), row(u, w)), (row(u, a, b), row(v, w))}
    expected = middle | {(row(u, v, z), row(a, b))}
    expected |= {(row(a, b, w), row(x, y)) for x, y in product([i, u], [j, v])}
    if negative == 'additional pair':
        expected.pop()
    need(actual == expected and alt == middle, 'additional pair')
    # Both uses at a position with common triple u v z and added points a,b.
    common = row(u, v, z)
    covered = {row(u, a, v), row(u, a, z), row(a, b, z)}
    if negative == 'mixed payment':
        covered.remove(row(a, b, z))
    need(all(any(f <= (common - {h}) | {a, b} for f in covered) for h in common),
         'mixed payment')
    return len(actual), len(alt)


def grouped_payments(negative=None):
    """All classes of common triples, recorded as binary words."""
    labels = tuple(product(range(2), repeat=3))
    hist = [0] * 5
    for mask in range(1, 1 << len(labels)):
        present = [v for i, v in enumerate(labels) if mask >> i & 1]
        dist = [sum(a != b for a, b in zip(x, y)) for x, y in combinations(present, 2)]
        if any(d < 2 for d in dist):
            continue
        n = len(present)
        hist[n] += 1
        if n >= 3:
            chosen = [{((i+1) % 3, x) for x in [0, 1]} for i in range(3)]
        elif n == 2 and dist == [2]:
            left, right = present
            agree = next(i for i in range(3) if left[i] == right[i])
            chosen = [{(agree, left[agree])} for _ in range(3)]
            chosen[agree] = {((agree+1) % 3, x) for x in [0, 1]}
        else:
            continue
        if negative == 'grouped payments':
            chosen[0].clear()
        need(sum(map(len, chosen)) <= 2*n, 'joint budget')
        need(all(any((j, v[j]) in chosen[i] for j in range(3) if i != j)
                 for i in range(3) for v in present), 'grouped payments')
    return tuple(hist[1:])


def main():
    for label, fn in [
        ('Four-single incidence types and table rows', table),
        ('Expansion types, nonempty cubic remainders, extra cubic samples', expansion),
        ('Nonempty subsets checked in the first chain example', sharpness),
        ('Cycle patterns of lengths 3 to 9', cycles),
        ('Blocked runs of lengths 0 to 6', intervals),
        ('Maximum packings and representative choices in Section 9', examples),
        ('Assignment counts in the two witness examples', witnesses),
        ('Additional pairs and form I alternatives', group_geometry),
        ('Permitted classes with 1 to 4 pairs', grouped_payments),
    ]:
        print(label, fn())
    # Each altered input must be rejected for its intended reason.
    tests = [(table, 'types'), (table, 'representative'), (table, 'Lean table'),
             (expansion, 'expansion'), (sharpness, 'sharpness'), (cycles, 'cycles'),
             (intervals, 'intervals'), (examples, 'separation'), (witnesses, 'witnesses'),
             (group_geometry, 'additional pair'), (group_geometry, 'mixed payment'),
             (grouped_payments, 'grouped payments')]
    for fn, mutation in tests:
        try:
            fn(mutation)
        except AssertionError as error:
            need(str(error) == mutation, 'unexpected failure for ' + mutation)
        else:
            raise AssertionError('accepted mutation ' + mutation)
    print('Negative controls rejected', len(tests))


if __name__ == '__main__':
    main()

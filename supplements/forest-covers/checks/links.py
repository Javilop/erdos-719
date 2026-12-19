"""Finite two-leaf checks for Forest covers of triples and four-sets.
Javi Lopez with OpenAI Codex (GPT-6). MIT. Python 3.10+.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pieces import Failure, check, labels, pair, pairs

# 0 is a full short profile, 1,2,3 omit ay, yz, az respectively for
# parent y and middle point z. 4 is the long profile.


def length(k):
    return 3 if k < 4 else 5


def path(p):
    return {pair(p[i:i + 2]) for i in range(len(p) - 1)}


def rows(x, b, p, k):
    es = path(p)
    if k < 4:
        es |= {d + z for z in p for d in ('a', b)}
        es.add('a' + b)
        if k:
            es.remove(('', 'a' + b, b + p[1], 'a' + p[1])[k])
    else:
        es |= {d + z for j, z in enumerate(p) if j != 2 for d in ('a', b)}
    return frozenset(pair(x + e) for e in es)


def identify(length, points, new='56789'):
    if not length:
        yield ''
        return
    for z in points:
        for tail in identify(length - 1, points.replace(z, ''), new):
            yield z + tail
    for tail in identify(length - 1, points, new[1:]):
        yield new[0] + tail


def forest(edges):
    # Repeatedly eliminate an edge with a leaf.
    while edges:
        degree = Counter(v for e in edges for v in e)
        remaining = {e for e in edges if all(degree[v] > 1 for v in e)}
        if remaining == edges:
            return False
        edges = remaining
    return True


def inspect(h, packed, paid, centres='xX'):
    check(bool(packed) and packed <= h, 'bad packing')
    used = labels(packed)
    check(len(used) == 3 * len(packed), 'conflicting triples')
    check(len(paid) <= 2 * len(packed), 'budget')
    check(all(set(e).intersection(centres) or e in paid for e in used),
          'unpaid external pair')
    check(all(not pairs(t) & used or pairs(t) & paid for t in h),
          'uncovered contact')


@cache
def solve_side(side):
    # Matchings consist of triples at one centre, omitting mixed triples.
    choices = [(frozenset(), frozenset())]
    for t in sorted(side):
        choices.extend([(j | {t}, v | pairs(t)) for j, v in choices if not v & pairs(t)])
    return sorted(choices, key=lambda a: -len(a[0]))


def reduce_two(h):
    rows = sorted(h)
    hits = {e: sum(1 << i for i, t in enumerate(rows) if e in pairs(t))
            for e in labels(rows)}

    @cache
    def cover(mask):
        if not mask:
            return frozenset()
        t = rows[mask.bit_length() - 1]
        return min((cover(mask & ~hits[e]) | {e} for e in pairs(t)), key=len)

    def options(x, y):
        side = frozenset(t for t in h if x in t and y not in t)
        for j, u in solve_side(side):
            touch, covered = 0, 0
            for e in u:
                touch |= hits[e]
                if x not in e:
                    covered |= hits[e]
            yield j, u, touch & ~covered, covered

    right = list(options('X', 'x'))
    for j, u, a, r in options('x', 'X'):
        for k, v, b, s in right:
            if u & v or not (j or k):
                continue
            extra = cover((a & ~s) | (b & ~r))
            if len(extra) <= len(j) + len(k):
                paid = {e for e in u | v if 'x' not in e and 'X' not in e}
                inspect(h, j | k, paid | extra)
                cover.cache_clear()
                return True
    return False


def adjacent():
    checked = 0
    for i, j in product(range(5), repeat=2):
        p = 'Xd012'[:length(i)]
        for tail in identify(length(j) - 2, p[2:]):
            q = 'xb' + tail
            if not forest(path(p) | path(q)):
                continue
            left, right = rows('x', 'b', p, i), rows('X', 'd', q, j)
            check(len(left & right) == 3, 'mixed triples')
            check(reduce_two(left | right), f'adjacent {i} {j} {p} {q}')
            checked += 1
    print(f'{checked} pairs of nonadjacent forest leaves in a triple')


def forbidden(i, j, p, q):
    if {p[0], p[-1]} & {q[0], q[-1]}:
        return 'end'
    common = path(p) & path(q)
    if not common:
        return None
    if len(common) > 1:
        return 'several'
    e = next(iter(common))
    if (i == 4 and e not in path(p[1:4])) or (j == 4 and e not in path(q[1:4])):
        return 'terminal'
    if i < 4 and j < 4:
        return 'short'
    if i == 4 and j == 4:
        return None
    if j == 4:
        i, j, p, q = j, i, q, p
    # q is short and p is long. The short path can only extend an
    # internal edge with the long middle as an endpoint.
    if j not in (0, 1) or p[2] == q[1]:
        return 'marked'
    return None


def siblings():
    stats = Counter()
    for i, j in product(range(5), repeat=2):
        p = '01234'[:length(i)]
        for q in identify(length(j), p):
            if not forest(path(p) | path(q)):
                continue
            test = forbidden(i, j, p, q)
            if test:
                h = rows('x', 'y', p, i) | rows('X', 'y', q, j)
                check(reduce_two(h), f'siblings {i} {j} {p} {q}')
                stats[test] += 1
    for case in ('end', 'several', 'terminal', 'short', 'marked'):
        print(f'{stats[case]} sibling pairs, {case}')
    print(f'{sum(stats.values())} sibling pairs in total')


def long_end():
    h = rows('x', 'y', '12345', 4) | {'12a'}
    p = frozenset(pair(t) for t in ('12a', 'x1y', 'x23', 'x5a'))
    c = pairs('12a') | {pair(e) for e in ('1y', '23', '5a', 'x4', 'xy')}
    inspect(h, p, c, 'x')
    for packed, paid in ((p, c - {'12'}), (p, c | {'15'}), (p | {'12x'}, c | {'12'}),
                         (p - {'12a'}, c), (p, c - {'4x'})):
        try:
            inspect(h, packed, paid, 'x')
        except Failure:
            continue
        raise Failure('bad long-end construction accepted')
    check(forbidden(4, 4, '01234', '52167') is None, 'reversed middle')
    print('Long-end check and five negative controls')


if __name__ == '__main__':
    adjacent()
    siblings()
    long_end()

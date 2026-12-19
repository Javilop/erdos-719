"""Small pieces for Forest covers of triples and four-sets.
Javi Lopez with OpenAI Codex (GPT-6). MIT. Python 3.10+.

This program builds the local strategies from triples. It does not read the
lists of inductive bounds. Its first argument is an output filename for the
strategy lists used by close.cpp.
"""
from functools import cache
from itertools import combinations, product
from pathlib import Path
import sys


class Failure(Exception):
    pass


def check(ok, message):
    if not ok:
        raise Failure(message)


def pair(s):
    return ''.join(sorted(s))


@cache
def pairs(t):
    return frozenset(pair(p) for p in combinations(t, 2))


def labels(rows):
    return frozenset(e for t in rows for e in pairs(t))


def outside(e):
    return set(e).isdisjoint('xyX')


def inspect(rows, front, force, packed, paid):
    used = labels(packed)
    check(packed <= rows, 'packed absent row')
    check(len(used) == 3 * len(packed), 'repeated pair')
    check(all(pairs(t) & paid for t in rows), 'uncovered row')
    check(all(e in paid or (not outside(e) and e not in force) for e in used),
          'unpaid contact outside the piece')
    return paid & front, used & front, 2 * len(packed) - len(paid - front)


def thin(candidates):
    """Keep possible strategies. Discarding any of them is safe."""
    best = {}
    for (r, o, h), witness in candidates:
        if (r, o) not in best or h > best[r, o][0]:
            best[r, o] = h, witness
    out = {}
    order = sorted(best, key=lambda a: (-best[a][0], len(a[0]) + len(a[1])))
    for r, o in order:
        if any(s <= r and t <= o for s, t, _ in out):
            continue
        h, witness = best[r, o]
        out[r, o, h] = witness
    return out


def packings(rows):
    """Build by adjoining one triple to a previously constructed packing."""
    ans = [(frozenset(), frozenset())]
    for t in sorted(rows):
        ans.extend([(p | {t}, u | pairs(t)) for p, u in ans if not u & pairs(t)])
    return ans


def local(rows, front, force):
    @cache
    def pay(rest):
        if not rest:
            return (frozenset(),)
        options = set()
        for e in pairs(min(rest)):
            rem = frozenset(t for t in rest if e not in pairs(t))
            for z in pay(rem):
                options.add(z | {e})
        small = []
        for option in sorted(options, key=len):
            if all(not p <= option for p in small):
                small.append(option)
        return tuple(small)

    def candidates():
        for packed, used in packings(rows):
            buy = frozenset(e for e in used if outside(e) or e in force)
            rest = frozenset(t for t in rows if not pairs(t) & buy)
            for extra in pay(rest):
                paid = buy | extra
                yield ((paid & front, used & front, 2 * len(packed) - len(paid - front)),
                       (packed, paid))

    result = thin(candidates())
    pay.cache_clear()
    return result


def strategies(rows, front, force):
    boundary = frozenset(e for e in front if e is not None)
    if any('X' in t for t in rows):
        # Split the marked piece at all pairs common to its two parts.
        left = frozenset(t for t in rows if 'x' in t)
        right = rows - left
        union = boundary | (labels(left) & labels(right))
        a = local(left, union, force)
        b = local(right, union, force)

        def candidates():
            for (_, s, _), (p, c) in a.items():
                for (_, t, _), (q, d) in b.items():
                    if s & t:
                        continue
                    packed, paid = p | q, c | d
                    yield ((paid & boundary, (s | t) & boundary,
                            2 * len(packed) - len(paid - boundary)), (packed, paid))

        data = thin(candidates())
    else:
        data = local(rows, boundary, force)

    def number(es):
        return sum(1 << i for i, e in enumerate(front) if e in es)

    result = []
    for key, (packed, paid) in data.items():
        check(inspect(rows, boundary, force, packed, paid) == key, 'bad strategy')
        r, o, gain = key
        result.append((number(r), number(o), gain))
    check(result and len(set(result)) == len(result), 'bad boundary encoding')
    return sorted(result)


def short(x, p, q, r, miss, arms):
    # The path is p,q,r. The missing endpoint pair is pr.
    rows = [x + p + q, x + q + r]
    rows.extend(x + u + v for u in (p, r) for v in 'ay')
    for i, e in enumerate(('ay', 'y' + q, 'a' + q), 1):
        if i != miss:
            rows.append(x + e)
    if arms & 1:
        rows.append('y' + p + q)
    if arms & 2:
        rows.append('y' + q + r)
    return rows


def long(path):
    u, z, _, s, w = path
    rows = ['x' + path[i:i + 2] for i in range(4)]
    return rows + ['x' + b + d for b in (u, z, s, w) for d in 'ay']


def pieces():
    # The three coordinates after the global one are output, left, right.
    for i in range(4):
        rows = [t for j, t in enumerate(('yau', 'ycu')) if i >> j & 1]
        yield f'V{i}', 'u--', rows, '', '-'
    yield 'E', 'uv-', ['yuv'], '', '-'

    for miss, arms in product(range(4), repeat=2):
        for kind, path in (('P', 'uvw'), ('Q', 'vuw'), ('C', 'vcw'), ('D', 'cvw')):
            rows = short('x', *path, miss, arms)
            coords = 'uvw' if kind in 'PQ' else '-vw'
            yield f'{kind}{miss}{arms}', coords, rows, '', '-'

    for i in range(2):
        rows = long('vzrsw') + ['yzr'] * i
        for c in '-rs':
            yield f'T{c}{i}', 'wvz', rows, 'rs', c
        yield f'U{i}', '-vz', rows, 'rsw', 'w'
        for j in range(2):
            yield f'H{i}{j}', 'svz', rows + ['ysr'] * j, 'rw', '-'

    for ay, tz, rz in product(range(2), repeat=3):
        other = short('X', 'r', 'z', 't', 0 if ay else 1, rz + 2 * tz)
        for c in '-sw':
            yield f'N{c}{ay}{tz}{rz}', 'zvt', long('vzrsw') + other, 'rsw', c
        yield f'O{ay}{tz}{rz}', 'zvt', long('wzrsv') + other, 'rsw', '-'


def normalize(coords, rows, force, c):
    triples = frozenset(pair(t.replace(c, 'c')) for t in rows)
    check(len(triples) == len(rows) and all(len(set(t)) == 3 for t in triples),
          'invalid triple after substitution')
    front = [pair('ya'), pair('yc')]
    for u in coords:
        front.extend([None, None] if u == '-' else [pair('y' + u), pair('a' + u)])
    check(len(front) == 8 and len(set(front) - {None}) == 8 - front.count(None),
          'non-distinct boundary')
    forced = frozenset(pair('y' + p) for p in force if p != c)
    check(not forced & set(front), 'boundary also marked as interior')
    return triples, front, forced


def negative():
    def expect(f):
        try:
            f()
        except Failure:
            return
        raise Failure('bad local strategy accepted')

    f = frozenset
    t = f(['avx', 'awx'])
    expect(lambda: inspect(t, f(), f(), f(['ayx']), f(['ax'])))
    expect(lambda: inspect(t, f(), f(), t, labels(t)))
    expect(lambda: inspect(t, f(), f(), f(['avx']), f(['av'])))
    expect(lambda: inspect(t, f(), f(), f(['avx']), f(['ax'])))
    expect(lambda: inspect(f(['sxy']), f(), f(['sy']), f(['sxy']), f(['xy'])))
    expect(lambda: normalize('vzt', ['yzr', 'yzc'], '', 'r'))
    expect(lambda: normalize('vvt', ['vzX'], '', '-'))
    u = f(['rxz', 'Xrz'])
    expect(lambda: inspect(u, f(), f(), u, f(['rz'])))
    return 8


def main():
    variants, count = 0, 0
    with Path(sys.argv[1]).open('w', encoding='ascii') as out:
        for key, coords, rows, force, c in pieces():
            data = strategies(*normalize(coords, rows, force, c))
            print(key, len(data), file=out)
            for term in data:
                print(*term, file=out)
            variants += 1
            count += len(data)
    print(f'{variants} local pieces, {count} checked strategies')
    print(f'{negative()} negative controls for the local rules')


if __name__ == '__main__':
    main()

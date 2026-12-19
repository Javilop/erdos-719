"""Direct incidence checks for the all-rank exchange.

Point types are tuples. Multiple copies of a type denote distinct points.
Terminal indices appear in order of first occurrence across an ordered
tuple. A fresh index has its exact number of choices as a multiplicity.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod


def check(statement, *info):
    if not statement:
        raise ArithmeticError(info)


class System:
    def __init__(self, rank, b, groups=None):
        self.r = rank
        self.m = rank - 2
        self.b = b
        self.k = 100 * rank if groups is None else groups
        self.h = self.k * b
        self.s = 8 * self.h
        self.t = (self.k - 1) * b
        self.total = self.k * self.t
        self.n = self.total + self.h + self.s + 2 * self.m * b
        self.pools = [('u', i, j) for i in range(self.m) for j in (1, -1)]

    def choices(self, pts):
        """Choices for one more point, modulo fresh terminal indices."""
        b, k = self.b, self.k
        r = 1 + max((i for x in pts if x[0] in ('a', 'x')
                     for i in x[1:]), default=-1)
        for v in self.pools:
            mult = b - pts.count(v)
            if mult:
                yield v, mult
        z = ('z',)
        yield z, self.s - pts.count(z)
        for i in range(min(r + 1, k)):
            weight = k - r if i == r else 1
            v = ('a', i)
            mult = b - pts.count(v)
            if mult:
                yield v, mult * weight
            rr = max(r, i + 1)
            for j in range(min(rr + 1, k)):
                if j == i:
                    continue
                v = ('x', i, j)
                mult = b - pts.count(v)
                if mult:
                    yield v, mult * weight * (k - rr if j == rr else 1)

    def tuples(self, target, pts=(), weight=1):
        if len(pts) == target:
            yield pts, weight
            return
        for v, count in self.choices(pts):
            yield from self.tuples(target, pts + (v,), weight * count)

    def label(self, pts):
        return self.sorted_label(tuple(sorted(pts)))

    @lru_cache(maxsize=60000)
    def sorted_label(self, pts):
        u, a, x, z = ([v for v in pts if v[0] == c] for c in 'uaxz')
        indices = {v[1] for v in u}
        m = self.m
        if len(u) == m and len(indices) == m:
            source = 1 if prod(v[2] for v in u) == 1 else 2
            dest = 3 - source
            if len(a) == len(x) == 1:
                if x[0][source] == a[0][1]:
                    return 'source'
                if x[0][dest] == a[0][1]:
                    return 'destination'
                return 'bad'
            if len(x) == 2 and x[0][dest] == x[1][dest]:
                return 'C'
        if len(u) == len(indices) == m - 1 and len(x) == 1:
            if len(a) == len(z) == 1 and a[0][1] in x[0][1:]:
                return 'D'
            if len(a) == 2 and a[0] == a[1] and a[0][1] in x[0][1:]:
                return 'E'
        if (len(u) == m + 1 and len(indices) == m and len(a) == 1
                and len(set(u)) < len(u)):
            return 'F'
        return 'fixed'

    def special(self, pts):
        return (len({v[1] for v in pts if v[0] == 'u'}) == self.m
                and sum(v[0] == 'a' for v in pts) == 1)

    def regular(self, pts):
        return not any(self.special(pts[:i] + pts[i+1:]) for i in range(self.r))

    def opposite(self, a, v, w):
        return [self.label(a[:i] + a[i+1:] + (v, w)) for i in range(self.r - 1)]


def orbit(rank, b):
    system = System(rank, b)
    r, n, k = rank, system.n, system.k
    m, t, s, h, total = system.m, system.t, system.s, system.h, system.total
    old = {'source', 'fixed'}
    new = {'destination', 'fixed'}
    cde = {'C', 'D', 'E'}
    signatures = full = deleted = 0
    labels = Counter()
    for core, multiplicity in system.tuples(r - 1):
        choices = [(v, count, system.label(core + (v,)))
                   for v, count in system.choices(core)]
        check(sum(c for v, c, f in choices) == n - r + 1)
        card = sum(c for v, c, f in choices if f in old)
        positions = sum(c for v, c, f in choices if f in old and v[0] == 'x')
        source = sum(c for v, c, f in choices if f == 'source')
        special = system.special(core)
        check(sum(c for v, c, f in choices if f in cde) <= 12 * h)
        if special:
            check(card == t + h - 1 + m*b + s and source == positions == t)
        else:
            check(source <= b and positions >= total - 2*t - r)
        for v, vm, first in choices:
            label = core + (v,)
            labels[first] += multiplicity * vm
            degree = critical = missed = 0
            extra = Counter()
            for w, wm in system.choices(label):
                second = system.label(core + (w,))
                rest = system.opposite(core, v, w)
                border = rest + [first, second]
                weight = multiplicity * vm * wm
                signatures += 1
                full += weight
                active = all(z in old for z in border)
                after = all(z in new for z in border)
                if after:
                    check(active and 'destination' not in border)
                if active and not after:
                    deleted += weight
                    check(border.count('source') == 2)
                adj = all(z in old for z in rest)
                if adj and second in old:
                    degree += wm
                    extra[w[0]] += wm
                    if w[0] == 'x' and second == 'fixed' and 'source' not in rest:
                        critical += wm
                if first not in old and second not in old and not adj:
                    if special and v[0] == w[0] == 'x':
                        missed += wm
                    if not special and first not in cde and second not in cde:
                        missed += wm
                if special and first in old and second in old:
                    if v[0] == 'x':
                        check(not adj or w[0] == 'x')
                    if v[0] == 'z':
                        check(adj == (w[0] != 'x'))
            if first == 'source':
                check(degree == t - b, label, degree)
            elif first == 'fixed':
                if system.regular(label):
                    check(degree >= total - r - 2*r*t)
                else:
                    check(degree >= s - r)
            elif first in cde:
                check(critical >= total - 2*t)
            elif first in ('F', 'bad'):
                check(extra['z'] == s)
            elif first == 'destination':
                check(degree >= t)
                if special:
                    check(extra == {'x': t, 'u': m*b, 'a': b})
            if special:
                check(missed <= t-1)
            else:
                check(missed <= b-1)
    factor = prod(range(1, r+1))
    check(full == prod(range(n-r, n+1)))
    check(sum(labels.values()) == prod(range(n-r+1, n+1)))
    check(labels['source'] == labels['destination'] == factor * (2*b)**m*h*t)
    check(deleted == (r+1)*factor * (2*b)**m*h*comb(k-1, 2)*b**2)
    print('r', r, 'b', b, 'n', n, 'ordered signatures', signatures,
          'changed faces', labels['source']//factor, 'removed rows', deleted//((r+1)*factor))
    system.sorted_label.cache_clear()


if __name__ == '__main__':
    orbit(3, 1)
    orbit(3, 5)
    orbit(4, 2)

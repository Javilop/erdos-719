"""Independent finite checks for Persistence after deletion at any active point.
Javi Lopez, with OpenAI Codex (GPT-6). MIT license. Python 3.11+.
"""
from functools import lru_cache
from itertools import combinations
import sys


def require(test, label):
    if not test:
        raise ValueError(label)


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low


def graphs(n, mutation=None):
    """Enumerate graphs as masks over the list of unordered vertex pairs."""
    vertices = (1 << n) - 1
    points = tuple(bits(vertices))
    edges = [u | w for u, w in combinations(points, 2)]
    inc = [sum(1 << i for i, a in enumerate(edges) if a & s)
           for s in range(vertices + 1)]
    match = {0: 0}
    for i, a in enumerate(edges):
        for m, ends in tuple(match.items()):
            if not (a & ends):
                match[m | (1 << i)] = a | ends

    # Padding a cover to exactly the matching size preserves coverage.
    tests = []
    for m, ends in match.items():
        if m:
            forbidden = {inc[ends] & ~m & ~inc[c] for c in subsets(vertices)
                         if c.bit_count() == m.bit_count()}
            tests.append((m, sorted(forbidden)))

    def reducible(g):
        return any(g & m == m and any(not (g & f) for f in forbidden)
                   for m, forbidden in tests)

    ng = splits = 0
    for g in range(1, 1 << len(edges)):
        delta = min((inc[u] & g).bit_count() for u in points)
        if not delta or (mutation != 'skip-reductions' and reducible(g)):
            continue
        ng += 1
        require(n >= 5, 'small component')
        require(delta >= n - 2, 'minimum degree through six')

        for deleted in subsets(vertices):
            # For the graph lemma count trees directly, including isolates.
            left = vertices ^ deleted
            trees = 0
            while left:
                c = left & -left
                while True:
                    neighbours = 0
                    for a in bits(g & ~inc[deleted] & inc[c]):
                        neighbours |= edges[a.bit_length() - 1]
                    if not (neighbours & ~c):
                        break
                    c |= neighbours
                trees += (g & ~inc[deleted] & inc[c]).bit_count() == c.bit_count() - 1
                left ^= c
            require(trees < max(1, deleted.bit_count()), 'tree count')
            size = deleted.bit_count()
            if size > 2:
                continue
            if size == 2 and not (g & (1 << edges.index(deleted))):
                continue
            outside = g & ~inc[deleted]
            order = n - size
            # A zero deletion also checks free u when v is absent.
            for a, ends in match.items():
                if a & outside != a:
                    continue
                splits += 1
                hmask = outside ^ a
                k, h = a.bit_count(), hmask.bit_count()
                if size == 2:
                    require(k <= h and 3 <= order <= k + h + 1, 'paired degrees')
                    if h == 1:
                        require(k == 1 and order == 3, 'low geometry')
                else:
                    require(4 <= order <= k + h <= 2*h, 'free degrees')
                    if h == 2:
                        require(k == 2 and hmask in match and order == 4, 'free two')
                    if h == 3 and order > ends.bit_count():
                        require(k == 1 and order == 4, 'free three')
                        for u in bits(vertices ^ deleted):
                            require((inc[u] & outside).bit_count() == 2, 'four-cycle')
                            require((inc[u] & g).bit_count() == 3, 'cycle centre')
                    if h == 3:
                        require(max((inc[u] & hmask).bit_count() for u in points) < 3,
                                'star excluded')
    return ng, splits


def identities(mutation=None):
    """Check affine identities on zero and the coordinate basis, scaled by six."""
    for i in range(-1, 8):
        d, b, x, y, e, p, a, beta = [6 * (j == i) for j in range(8)]
        r = x + y
        s = (2*d + 2*b + r) // 3
        c = 2*beta + r - 2*d - 2*b
        low = 2*beta + x - 2*d
        order = 12*a + r - 6*d - 2*b
        h = 3*a + x - 2*d
        k = x + 2*y - 2*e
        j = 2*(3*d+b+s-beta) - e - 4*p - 2
        v = d+b+3*e-2*s-a-1
        left = 2*(55*(d+s)-31*(3*d+b+s-beta))
        k1 = 14 if mutation == 'first-coefficient' else 13
        require(left == k1*c+3*order+36*(beta-a)+2*b, 'identity one')
        k2 = 42 if mutation == 'second-coefficient' else 43
        require(k2*e-12*p-24 == 18*v+3*j+2*h+2*low+4*k+c+order, 'identity two')


def six(mutation=None):
    """Six labelled points. Delete all possible pair-disjoint sets of triples."""
    vertices = 63
    pts = tuple(bits(vertices))
    triples = [sum(t) for t in combinations(pts, 3)]
    def incident(pair):
        return sum(1 << i for i, t in enumerate(triples) if t & pair == pair)
    covers = {x | y: incident(x | y) for x, y in combinations(pts, 2)}
    links = {x: incident(x) for x in pts}
    contacts = {}
    choices = {}
    for i, t in enumerate(triples):
        choice = [covers[t ^ u] for u in bits(t)]
        choices[1 << i] = choice
        contacts[1 << i] = choice[0] | choice[1] | choice[2]

    @lru_cache(maxsize=None)
    def packing(rows):
        if not rows:
            return 0
        first = rows & -rows
        return max(1 + packing(rows & ~contacts[first]), packing(rows ^ first))

    @lru_cache(maxsize=None)
    def cover(rows):
        if not rows:
            return 0
        return 1 + min(cover(rows & ~m) for m in choices[rows & -rows])

    def omissions(available):
        yield 0
        while available:
            i = available & -available
            available ^= i
            for other in omissions(available & ~contacts[i]):
                yield i | other

    # v=1 represents a fixed point. All labelled omissions are visited.
    # v=0 denotes an additional inactive point.
    count = cases = colourings = 0
    full = (1 << len(triples)) - 1
    for missing in omissions(full):
        rows = full ^ missing
        p, tau = packing(rows), cover(rows)
        count += 1
        for v in (1, 0):
            w = vertices ^ v
            at_v = rows & links.get(v, 0)
            gv = [triples[r.bit_length()-1] ^ v for r in bits(at_v)]
            matchings = [([], 0)]
            for edge in gv:
                matchings += [(a+[edge], used | edge)
                              for a, used in matchings if not (used & edge)]
            for a, used in matchings:
                cases += 1
                gamma = [x for x in gv if x not in a]
                urows = rows & ~at_v
                for edge in a:
                    urows &= ~covers[edge]
                s = urows.bit_count()
                e = s - packing(urows)
                d, b = len(a), (w ^ used).bit_count()
                require(d+s <= p+e, 'packing')
                require(62*tau+2*b <= 110*p+79*e, 'ordinary bound')
                h = {x: (urows & links[x]).bit_count() for x in bits(w)}
                lows = sum(x for x in bits(used) if h[x] == 1)
                f2 = sum(x for x in bits(w ^ used) if h[x] == 2)
                f3 = sum(x for x in bits(w ^ used) if h[x] == 3)

                xsum = sum(h[x]-1 for x in bits(used))
                ysum = sum(h[x]-2 for x in bits(w ^ used))
                alpha = max(z.bit_count() for z in subsets(w)
                            if all(z & g != g for g in gamma))
                require(xsum + 2*ysum >= 2*e, 'marks')
                require(3*alpha >= lows.bit_count(), 'low independence')
                require(12*alpha + xsum + ysum >= 6*d+2*b, 'random order')
                constraints = [g for g in gamma if g & lows == g and not (covers[g] & urows)]
                for r in bits(urows):
                    ls = tuple(bits(triples[r.bit_length()-1] & lows))
                    if len(ls) >= 2:
                        constraints.append(ls[0] | ls[1])
                selected = f2 | f3
                for i, j, k in combinations(bits(f3), 3):
                    if all(z in gamma for z in (i|j, j|k, k|i)):
                        selected &= ~k

                def cost(chosen):
                    remaining = urows
                    amount = d + (w ^ chosen).bit_count()
                    for g in gamma:
                        if g & chosen == g:
                            require(bool(remaining & covers[g]), 'prescribed payment')
                            remaining &= ~covers[g]
                            amount += 1
                    return amount + cover(remaining)

                pairs = 0
                for red in subsets(lows):
                    if any((red & edge).bit_count() != 1 for edge in constraints):
                        continue
                    if red > (red ^ lows):
                        continue
                    pairs += 1
                    blue = lows ^ red
                    total = cost(red | selected) + cost(blue | selected)
                    saving = lows.bit_count()+2*f2.bit_count()+f3.bit_count()
                    if mutation == 'excess-saving':
                        saving += 1
                    require(total <= 2*(3*d+b+s)-e-saving, 'colour average')
                require(pairs > 0, 'two-colourability')
                colourings += pairs
    return count, cases, colourings


def negative():
    for fn, mutation, label in [
        (lambda m: graphs(4, m), 'skip-reductions', 'small component'),
        (identities, 'first-coefficient', 'identity one'),
        (identities, 'second-coefficient', 'identity two'),
        (six, 'excess-saving', 'colour average'),
    ]:
        try:
            fn(mutation)
        except ValueError as exc:
            require(str(exc) == label, 'unexpected rejection')
            print('Rejected', mutation, 'at', label)
        else:
            raise RuntimeError('missed ' + mutation)


def main():
    if sys.argv[1:] == ['--negative']:
        negative()
        return
    require(len(sys.argv) == 1, 'unexpected arguments')
    identities()
    print('Both coefficient identities verified.')
    for n in range(2, 7):
        ng, ns = graphs(n)
        print('Order', n, 'irreducible labelled graphs', ng, 'local splits', ns)
    nt, nm, nc = six()
    print('Six-point families', nt, 'matching cases', nm, 'colour pairs', nc)


if __name__ == '__main__':
    main()

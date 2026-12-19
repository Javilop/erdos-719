"""All families on six labelled points, with every maximum packing."""
from itertools import combinations
from local import bits, need, subset, touch

def sets(k):
    return [sum(c) for c in combinations(bits(63), k)]

rows, faces, tops = map(sets, (4, 3, 5))
lookup = {1 << i: r for i, r in enumerate(rows)}
nhood = {bit: sum(b for b, t in lookup.items() if touch(r, t))
         for bit, r in lookup.items()}
occurs = {f: sum(b for b, t in lookup.items() if subset(f, t)) for f in faces}
contains = {p: sum(b for b, t in lookup.items() if subset(t, p)) for p in tops}
labels = {i: [f for f in faces if subset(f, t)] for i, t in lookup.items()}
size = 1 << len(rows)


def exact():
    packing, cover, active = [[0] * size for _ in range(3)]
    for family in range(1, size):
        first = family & -family
        packing[family] = max(packing[family ^ first],
                              1 + packing[family & ~nhood[first]])
        cover[family] = 1 + min(cover[family & ~occurs[f]]
                                for f in labels[first])
        active[family] = sum(bool(family & a) for a in occurs.values())
        need(5 * cover[family] <= active[family] + family.bit_count())
    return packing, cover, active


def prices():
    # One row and a clique of private members determine a top whenever
    # their contacts with the row use at least two different faces.
    table = {}
    for u in lookup:
        private = possible = nhood[u] ^ u
        while True:
            if all(touch(lookup[i], lookup[j]) for i, j in combinations(bits(private), 2)):
                entries = [lookup[i] for i in bits(private)]
                marks = len({v & lookup[u] for v in entries})
                support = 0
                if marks == 2:
                    support = contains[lookup[u] | entries[0]] & ~(u | private)
                table[u, private] = (support, {3: 1, 4: 3}.get(marks, 0))
            if not private:
                break
            private = (private - 1) & possible
    return table


def run():
    packing, cover, active = exact()
    price = prices()
    total = exceptional = threes = 0
    for M, m in enumerate(packing):
        if M.bit_count() != m:
            continue
        singles = {u: 0 for u in bits(M)}
        types = [0] * 5
        for bit in bits((size - 1) ^ M):
            owners = nhood[bit] & M
            types[owners.bit_count()] |= bit
            if owners.bit_count() == 1:
                singles[owners] |= bit
        paid = [f for u in bits(M) for f in labels[u]]
        rest = (size - 1) ^ M
        more = rest
        while True:
            family = more | M
            if packing[family] == m:
                total += 1
                n, p, tau = family.bit_count(), active[family], cover[family]
                x = [(more & mask).bit_count() for mask in types]
                need(x[0] == 0)
                q = sum(4 - (family & occurs[f]).bit_count() for f in paid)
                b = 0
                for u, available in singles.items():
                    support, fixed = price[u, available & more]
                    b += fixed + bool(support & more)
                exceptional += b > 0
                threes += x[3] > 0
                need(16 * m - q == 4 * m + sum(j * x[j] for j in range(5)))
                need(tau <= 4 * m - x[1] + x[3] + x[4] + b)
                need(6 * tau <= 18 * m + p - n - q + b - x[4])
            if not more:
                break
            more = (more - 1) & rest
    print("six-point families:", size)
    print("pairs of a family and a maximum packing:", total)
    print("positive support term:", exceptional)
    print("three-owner members present:", threes)


if __name__ == "__main__":
    run()

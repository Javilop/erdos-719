"""Local graph costs for the examples in Forest covers of triples and four-sets.
Javi Lopez with OpenAI Codex (GPT-6). MIT. Python 3.10+.
"""
from collections import Counter
from itertools import combinations as choose
from pieces import check


def costs(n, missing, shared):
    all_edges = set(choose(range(n), 2)) - set(missing)
    values = {}
    total = 0
    for size in range(1, n // 2 + 1):
        for chosen in choose(sorted(all_edges), size):
            touched = set().union(*chosen)
            if len(touched) != 2 * size:
                continue
            total += 1
            rest = [e for e in all_edges if e not in chosen and touched.intersection(e)]
            free = shared - touched
            for k in range(n + 1):
                if any(all((free | set(s)).intersection(e) for e in rest)
                       for s in choose(sorted(set(range(n)) - free), k)):
                    break
            kind = (size, len(shared & touched))
            values[kind] = min(k, values.get(kind, n))
            check(k > size or (n == 6 and kind == (2, 0) and k == 2),
                  'local graph cost')
    return total, values


def example():
    # A finite check of the indexing formula, independent of the general proof.
    length, q = 9, 157
    differences = Counter()
    for t in range(length - 1):
        points = [(u, (u * u + t * (2 * length + 1) * u) % q)
                  for u in range(length + 1)]
        for a in points:
            for b in points:
                if a != b:
                    differences[((a[0] - b[0]) % q, (a[1] - b[1]) % q)] += 1
    check(max(differences.values()) == 1, 'repeated ordered difference')
    print(f'{len(differences)} distinct ordered differences for L=9, q=157')


def main():
    for n, missing in ((5, [(0, 1)]), (6, [(2, 3), (4, 5)]),
                       (7, [(0, 1), (2, 3), (4, 5)])):
        total, result = costs(n, missing, set() if n == 5 else {0, 1})
        values = ' '.join(f'{k}/{s}={result[k, s]}' for k, s in sorted(result))
        print(f'Order {n}, {total} matchings, {values}')
    example()


if __name__ == '__main__':
    main()

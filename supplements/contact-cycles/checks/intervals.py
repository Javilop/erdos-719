"""Second enumeration through the entrances and exits of individual points."""
from itertools import combinations


def mask_sets(n):
    full = (1 << n) - 1
    choices = [[] for _ in range(n)]

    def rotate(s):
        return ((s << 1) & full) | (s >> (n-1))

    for s in range(1, full):
        entering = s & ~rotate(s)
        leaving = rotate(s) & ~s
        # A run of length one, present or absent, forces a chord at distance two.
        if (rotate(entering) & leaving) or (rotate(leaving) & entering):
            continue
        for i in range(n):
            if (entering >> i) & 1:
                choices[i].append((s, entering, leaving))

    def search(symbols, starts, ends, weight):
        if starts == full:
            masks = tuple(sorted(symbols + (full,)*(4-weight)))
            for i, j in combinations(range(n), 2):
                if 1 < j-i < n-1:
                    both = (1 << i) | (1 << j)
                    if sum(s & both == both for s in masks) > 2:
                        return
            yield masks
            return
        i = next(i for i in range(n) if not ((starts >> i) & 1))
        for s, entering, leaving in choices[i]:
            new = weight + (s & 1)
            if new > 4 or starts & entering or ends & leaving:
                continue
            yield from search(symbols + (s,), starts | entering, ends | leaving, new)

    yield from search((), 0, 0, 0)

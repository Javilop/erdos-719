"""Finite check for two distinct exposed requests at the same end."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product

from cover import key, need, row, touches


P = row(0, 1, 2, 3)
Q = row(1, 2, 3, 99)


def choices(existing, fresh, count):
    """Inject into known points and new names in first-appearance order."""
    if not count:
        yield ()
        return
    for v in existing:
        for rest in choices(existing - {v}, fresh, count-1):
            yield (v, *rest)
    for rest in choices(existing, fresh+1, count-1):
        yield (fresh, *rest)


def domain(k, a, b):
    return k, *sorted((a, b), key=key)


def description(a, b, c, p, q, d, z, e):
    i = domain(row(p, q), row(a, c), row(b, d))
    j = domain(row(a, z), row(p, d), row(c, e))
    return i, j, row(p, a, b, c), row(p, a, c, d)


@lru_cache(12000)
def options(d):
    k, (a, c), (b, e) = map(key, d)
    return ((row(*k, a, b), row(*k, c, e)), (row(*k, a, e), row(*k, c, b)))


@lru_cache(12000)
def shadow(d):
    return frozenset(u-{v} for opt in options(d) for u in opt for v in u)


def descriptions():
    # The label 012 is the first slot. Fix 0 before 1 by symmetry.
    for abc in permutations((0, 1, 2)):
        if abc.index(0) > abc.index(1):
            continue
        for e in (3, 8):
            first = description(*abc, 4, 5, 6, 7, e)
            old = set(range(4, 8 + int(e == 8)))
            for other in permutations((0, 1, 3)):
                for tail in choices(old, 9, 5):
                    yield first, description(*other, *tail)
                # The last hidden point alone is allowed to be in P.
                for tail in choices(old, 9, 4):
                    yield first, description(*other, *tail, 2)


def independent(groups):
    used = {P-{v} for v in P}
    for d in groups:
        if not used.isdisjoint(shadow(d)):
            return False
        used.update(shadow(d))
    return True


def improved(groups, t, u):
    for picked in product(*(options(d) for d in groups)):
        offered = [r for pair in picked for r in pair] + [Q]
        a = [r for r in offered if touches(t, r)]
        b = [r for r in offered if touches(u, r)]
        if len(a) == len(b) == 1 and a != b and Q not in a+b:
            # Pair the two old rows with their new alternatives and keep Q alone.
            return True
    return False


def check():
    count = Counter()
    for (i, j, t, d), (k, h, u, e) in descriptions():
        count["all"] += 1
        groups = tuple(dict.fromkeys((i, j, k, h)))
        if not independent(groups):
            continue
        count[len(groups)] += 1
        need(len(groups) == 4 and not touches(t, u), "repeated square or local contact")
        need(not touches(P, d) and not touches(P, e), "double touches an end")
        need(improved(groups, t, u), "no gain in paired positions")
    need(count == {"all": 49626, 4: 5618}, "configuration counts")
    print("Two-label configurations", count["all"], "independent with 2,3,4 squares",
          *(count[n] for n in range(2, 5)))


if __name__ == "__main__":
    check()

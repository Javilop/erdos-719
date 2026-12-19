"""Enumerate the two-colour configurations at a square."""
from collections import Counter
from itertools import product

from cover import faces, need, pay_two, sides
from examples import square


D = square("pq", "ac", "bd")
targets = {("abcd".index(s.slot), 1 << "pq".index(s.colour)): s.target
           for s in sides(D, 0)}


def safe(word):
    return not any(x & d and word[(i-1) % 4] & word[(i+1) % 4] & (3-d)
                   for i, x in enumerate(word) for d in (1, 2))


def permitted(a, b, r):
    # a is the local profile, b the double profile, r the assigned doubles.
    for i, d in enumerate(r):
        if not d:
            continue
        opposing = [j for j in ((i-1) % 4, (i+1) % 4) if a[j] & (3-d)]
        if len(opposing) > 1:
            return False
        for j in opposing:
            if a[(i+2) % 4] & d or b[(j+2) % 4] == 3-d:
                return False
    return True


def check():
    cost = Counter()
    safe_words = set()
    for word in product(range(4), repeat=4):
        if not safe(word):
            continue
        safe_words.add(word)
        rows = {t for (i, d), t in targets.items() if word[i] & d}
        bought = pay_two(rows)
        need(len(bought) <= 2 and all(any(f <= t for f in bought) for t in rows),
             "two-face cover")
        short = 0 if not rows else (1 if set.intersection(*(set(faces(t)) for t in rows)) else 2)
        need(short == len(bought), "unexpected local cost")
        cost[short] += 1
    need(cost == {0: 1, 1: 24, 2: 96}, "number of safe profiles")
    print("Final profiles at costs 0,1,2", *(cost[n] for n in range(3)))
    count = 0
    for a in safe_words:
        for b in product(range(3), repeat=4):
            if any(x & y for x, y in zip(a, b)):
                continue
            if any(b[i] and b[i] == b[i+2] for i in (0, 1)):
                continue
            for r in product(*[(0, t) if t else (0,) for t in b]):
                if not permitted(a, b, r):
                    continue
                need(tuple(x | y for x, y in zip(a, r)) in safe_words,
                     "two opposing neighbours")
                count += 1
    need(count == 5241, "intermediate count")
    print("Admissible local, double and assignment profiles", count)
    # A forbidden configuration together with a fourth row can need three faces.
    rejected = {frozenset(s) for s in ("pabc", "qbcd", "qabd", "qacd")}
    try:
        pay_two(rejected)
    except ValueError:
        print("Four-row control requires more than two faces")
    else:
        raise ValueError("two-face control accepted")


if __name__ == "__main__":
    check()

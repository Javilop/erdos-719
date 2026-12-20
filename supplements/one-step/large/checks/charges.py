"""Small direct tests for the argument charging a second loss.
Copyright (c) 2026 Javi Lopez. MIT, see ../../LICENSE.

The complete charge argument in the article works in arbitrary rank.
These supplementary tests use two small ranks and generate private
options by single changes from their representatives.
"""

from itertools import product


def run(k):
    T = frozenset(range(k))
    ext = frozenset(range(k, k + 10))
    a, A, v, x = range(4)
    b, B, e, w, W, g, G, _, _, _ = sorted(ext)
    points = T | ext

    def row(D, C):
        assert len(D) == len(C)
        return (T - set(D)) | set(C)

    def touch(X, Y):
        assert len(X) == len(Y) == k
        return len(X & Y) >= k - 1

    def edit(X):
        for d, h in product(X, points - X):
            yield d, h, (X - {d}) | {h}

    Ui, Uj = row([a], [b]), row([A], [B])
    Qj = row([a, A], [B, e])
    Up = row([v], [W])
    special = row([v, A], [W, b])

    def regular(direction, color, extra):
        yield "K", row([a, A], [b, color])
        if extra != B:
            yield "Q", row([a, A, direction], [b, extra, e])
        else:
            yield "L", row([a, direction], [b, B])
            for r in ext - {b, B, e, color}:
                yield "book", row([a, A, direction], [b, B, r])
            for r in T - {a, A, direction}:
                yield "top", row([a, A, direction, r], [b, B, color, e])

    def second(extra):
        yield from regular(x, W, extra)
        if extra != B:
            for alpha in (a, A):
                for gamma in (b, W):
                    yield "gain", row([alpha, x], [extra, gamma])

    tested = simultaneous = 0
    for extra, extra1 in product((B, g), (B, g, G)):
        helper = row([a, A, v], [b, extra, w])
        helper1 = row([a, A, x], [b, extra1, W])
        for _, _, O in edit(Up):
            if any(touch(O, X) for X in (Ui, Uj, helper, helper1, T, Qj)):
                continue
            for (name, Y), (name1, Y1) in product(regular(v, w, extra), second(extra1)):
                tested += 1
                if touch(O, Y) and touch(O, Y1):
                    simultaneous += 1
                    assert name == "book" and name1 == "K"
                    assert O == special
                    assert Y == row([a, A, v], [b, B, W])
                    assert len(Up - helper) == 3

    assert tested and simultaneous
    alternatives = books = tops = 0
    for d, h, alt in edit(Up):
        if alt == special or not touch(alt, special):
            continue
        if touch(alt, Ui) or touch(alt, Uj):
            continue
        assert not touch(alt, T)
        assert not touch(alt, Qj)
        assert (d == A) != (h == b)
        alternatives += 1
        for au, bu in product(T - {a, A, v}, ext - {b, B, W}):
            Uu = row([au], [bu])
            if touch(alt, Uu) or touch(special, Uu):
                continue
            for du, eu, O in edit(Uu):
                if not touch(O, alt) or any(touch(O, X) for X in (Ui, Uj, Up, T, special, Qj)):
                    continue
                if d == A:
                    books += 1
                    assert du == A and eu == W and bu == h
                    for direction in T - {a, A}:
                        for color in ext - {b, B, e}:
                            for extra in ext - {b, e, W, color}:
                                for _, Z in regular(direction, color, extra):
                                    assert not touch(O, Z)
                else:
                    tops += 1
                    assert du == v and eu == b and au == d
    assert min(alternatives, books, tops) > 0
    print("rank", k, "double tests", tested, "hits", simultaneous,
          "alternatives", alternatives, "certificates", books, tops)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so all assertions are checked")
    run(6)
    run(8)

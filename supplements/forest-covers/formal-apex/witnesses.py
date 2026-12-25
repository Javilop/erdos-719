#!/usr/bin/env python3
"""Check the explicit constructions in ARGUMENT.md. No search for packings.

Python 3.10+ and the standard library. Points use one character each. The two
leaves in Section 6 are x and X. Paths with either orientation are allowed.
All checks run under python -O as well.
"""
from collections import Counter
from itertools import combinations, product


class BadWitness(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise BadWitness(reason)


def row(points):
    return "".join(sorted(points))


def family(text):
    return {row(t) for t in text.split()}


def pairs(t):
    return {row(p) for p in combinations(t, 2)}


def labels(rows):
    return set().union(*(pairs(t) for t in rows))


def verify(star, pack, paid, centres, score=0, grants=(), outside=()):
    """The parameters grants and outside are paid pairs. Those in outside
    also occur in the packing at y, so they can be used only once.
    """
    extra = {row("y" + t) for t in outside}
    all_rows = pack | extra
    covered = paid | set(grants) | set(outside)
    require(bool(pack) and pack <= star, "absent packed row")
    require(all(t == row(t) and len(t) == len(set(t)) == 3 for t in all_rows), "bad row")
    require(all(t == row(t) and len(t) == len(set(t)) == 2 for t in covered), "bad label")
    require(not pack & extra and len(labels(all_rows)) == 3 * len(all_rows), "collision")
    require(all(set(t).intersection(centres) or t in covered for t in labels(pack)),
            "unpaid outside label")
    require(2 * len(pack) - len(paid - set(grants) - set(outside)) >= score, "budget")
    for t in star:
        require(bool(pairs(t) & covered), "uncovered " + t)


# Four short profiles, then the long one. A path is a string in traversal order.
def path(p):
    return {row(p[i:i + 2]) for i in range(len(p) - 1)}


def rows(x, b, p, k):
    graph = path(p)
    points = p if k < 4 else p[:2] + p[-2:]
    graph.update(row(u + v) for u in points for v in ("a", b))
    if k < 4:
        graph.add(row("a" + b))
        if k:
            graph.remove(row(("", "a" + b, b + p[1], "a" + p[1])[k]))
    return {row(x + t) for t in graph}


def single():
    tested = 0

    def apply(P, C, Q="ay", outside=(), gain=0):
        nonlocal tested
        verify(star, family(P), family(C), "xy", gain, family(Q), outside)
        tested += 1

    for k in range(4):
        star = rows("x", "y", "123", k)

        # Section 3. Exhaust the other matched pairs that affect the orientation.
        relevant = sorted(family("12 23 1a 3a"))
        for size in range(len(relevant) + 1):
            for edges in combinations(relevant, size):
                if len(set("".join(edges))) != 2 * len(edges):
                    continue
                if family("12 3a").intersection(edges):
                    apply("x23 x1a", "xy xa 1a", "12 23 ya", edges, 1)
                else:
                    apply("x12 x3a", "xy xa 3a", "12 23 ya", edges, 1)
        if k == 2:
            apply("xy1 x2a", "2a x1 x3", gain=1)
            apply("xya x12", "xa xy 12 x3")

        # Section 4. Reinstate one discarded match.
        apply("xy1 x23", "xy xa", "12 23 ya", gain=2)
        if k != 2:
            apply("xy2 x1a", "1a x2 x3", "ya y1 23", gain=1)

        # Section 5.1. The exceptional point c is 2.
        if k == 1:
            apply("xy2 x1a", "xy x2 1a x3", "ya y2")
            apply("xy2 x3a", "xy x2 3a x1", "ya y2", ["1a"])
        else:
            apply("xya x12", "xy xa 12 x3", "ya y2")
            apply("xya x23", "xy xa 23 x1", "ya y2", ["12"])
        if k == 3:
            apply("xy1 x3a", "x1 x3 3a", "ya y2", gain=1)
        else:
            apply("xy1 x2a", "x1 x3 2a", "ya y2", gain=1)

        # Section 5.2. The exceptional point c is 1.
        apply("x1a x23", "1a 23 x2 x3", "ya y1")
        apply("x12 x3a", "12 3a xa xy", "ya y1", ["23"])
        if k == 2:
            apply("xy1 x2a", "2a x1 x3", "ya y1", gain=1)
            apply("xya x12", "12 xa x3", "ya y1", gain=1)
        if k != 1:
            apply("xya x12", "12 xa xy", "ya y1", ["23"], 1)
        if k == 3:
            apply("xy1 x3a", "3a x1 x3", "ya y1 y2", ["23"], 1)
        else:
            apply("xy1 x2a", "2a x1 x3", "ya y1 y2", ["23"], 1)
        apply("xy1 x3a", "3a x2 xa", "ya y1 y3", ["23"], 1)
        apply("x12 x3a", "12 3a xa xy", "ya y1", ["23", "1a"])

    star = rows("x", "y", "12345", 4)
    apply("x12 x45", "xa xy", "12 23 34 45 ya", gain=2)
    apply("x12 x34 x5a", "xa xy 5a", "12 23 34 45 ya", gain=3)
    require(tested == 76, "single count")
    print(f"Checked {tested} local constructions and scores in Sections 3–5.")


def prescribe(x, M, C):
    return ({row(x + e) for e in M}, {row(x + t) for t in C} | {row(e) for e in M})


def combine(P, Q, extra=()):
    return P[0] | Q[0], P[1] | Q[1] | {row(e) for e in extra}


def different(x, b, d, p, i, X, q, j):
    """Section 6.1. Distinct parents b and d. Paths start Xd and xb."""
    if i == 4 and j != 4:
        return different(X, d, b, q, j, x, p, i)
    K = set("abd")

    def options(x, b, p, k):
        return sorted(t.replace(x, "") for t in rows(x, b, p, k) if set(t) - {x} <= K)

    def short(x, e, u, c):
        h, = K - set(e)
        return prescribe(x, [e, h + u], c)

    if j != 4:
        e = options(x, b, p, i)[0]
        f = next(t for t in options(X, d, q, j) if t != e)
        g = row(K - (set(e) & set(f)))
        return combine(short(x, e, p[-1], p[-1]), short(X, f, q[-1], q[-1]), [g, x + X])

    if i != 4:
        e = row("a" + b)
        f = next(t for t in options(x, b, p, i) if t != e)
        return combine(short(x, f, p[-1], p[-1] + d),
                       prescribe(X, [e, q[2:4], d + q[-1]], e + q[3]))

    r, s, w = p[2:]
    R, S, W = q[2:]
    if row(r + s) != row(R + S):
        return combine(prescribe(x, [b + d, r + s, "a" + w], b + d + s),
                       prescribe(X, ["a" + b, R + S, d + W], "a" + b + S))
    return combine(prescribe(x, ["a" + d, r + s, b + w], "a" + d + s),
                   prescribe(X, [b + R, "a" + S, d + W], b + S + W))


def ends(p):
    return {p[0], p[-1]}


def same(x, p, i, X, q, j):
    """Section 6.2. Only the exclusions used in the new proof are tested."""
    if ends(p) & ends(q):
        u = sorted(ends(p) & ends(q))[0]
        if p[-1] == u:
            p = p[::-1]
        if q[-1] == u:
            q = q[::-1]

        def turn(x, p, a, b, reserved=""):
            if len(p) == 3:
                return prescribe(x, [b + u, a + p[-1]], p[1] + b)
            e = p[1:3] if row(p[1:3]) != row(reserved) else p[2:4]
            return prescribe(x, [b + u, a + p[-1], e], p[1] + p[3] + b)

        return combine(turn(x, p, "a", "y"), turn(X, q, "y", "a", p[1:3]))

    for left, P, k, right, Q, m in [(x, p, i, X, q, j), (X, q, j, x, p, i)]:
        if k != 4:
            continue
        for direction in (P, P[::-1]):
            u, z, r, s, w = direction
            if row(u + z) not in path(Q):
                continue
            L = prescribe(left, ["a" + z, "y" + u, s + w], r + "ay")
            if z in ends(Q):
                t = Q if Q[0] == z else Q[::-1]
                if m != 4:
                    return combine(L, prescribe(right, [u + z, "a" + t[-1]], u + "y"))
                return combine(L, prescribe(right, [u + z, "y" + t[3], "a" + t[4]],
                                              u + t[3] + "y"))
            t = Q if row(Q[1:3]) == row(u + z) else Q[::-1]
            if t[1] == u:
                L = prescribe(left, ["a" + u, z + r, s + w], r + "ay")
            return combine(L, prescribe(right, ["y" + t[0], t[1:3], "a" + t[4]],
                                          t[0] + t[3] + "y"))

    if i != 4 and j != 4 and path(p) & path(q):
        if row(p[:2]) not in path(q):
            p = p[::-1]
        if row(q[:2]) not in path(p):
            q = q[::-1]
        u, z, w = p
        t = q[-1]
        for a, b in (("a", "y"), ("y", "a")):
            if row(x + z + a) in rows(x, "y", p, i) and row(X + u + b) in rows(X, "y", q, j):
                return combine(prescribe(x, [z + a, w + b], z + a),
                               prescribe(X, [u + b, t + a], u + b))
        b = "a" if row(x + z + "a") in rows(x, "y", p, i) else "y"
        a = "a" if b == "y" else "y"
        return combine(prescribe(x, [u + a, z + b], w),
                       prescribe(X, [u + b, z + a], t), [u + z, "ay"])
    for left, P, right, Q in [(x, p, X, q), (X, q, x, p)]:
        if len(P) != 3 or len(Q) != 5:
            continue
        for short in (P, P[::-1]):
            u, z, t = short
            for long in (Q, Q[::-1]):
                v, U, Z, s, w = long
                if U == u and Z == z:
                    return combine(prescribe(left, ["a" + u, z + t], "ay"),
                                   prescribe(right, ["y" + v, u + z, "a" + w], v + s + "y"))
    raise BadWitness("missing common-parent prescription")


def excluded(p, q):
    if ends(p) & ends(q):
        return True
    common = path(p) & path(q)
    if len(p) == len(q) == 3:
        return bool(common)
    if len(p) != len(q) and common and p[len(p)//2] == q[len(q)//2]:
        return True
    return any(len(t) == 5 and common.intersection({row(t[:2]), row(t[-2:])}) for t in (p, q))


def identify(size, source, unused="56789"):
    """Injective second string. Names from the first string may be reused."""
    if not size:
        yield ""
        return
    for v in source:
        for rest in identify(size - 1, source.replace(v, ""), unused):
            yield v + rest
    for rest in identify(size - 1, source, unused[1:]):
        yield unused[0] + rest


def acyclic(edges):
    while edges:
        degree = Counter(v for e in edges for v in e)
        remaining = {e for e in edges if all(degree[v] > 1 for v in e)}
        if remaining == edges:
            return False
        edges = remaining
    return True


def double():
    total = distinct = common = 0
    for i, j in product(range(5), repeat=2):
        n = 5 if i == 4 else 3
        m = 5 if j == 4 else 3

        p = "Xd012"[:n]
        for tail in identify(m - 2, p[2:]):
            q = "xb" + tail
            star = rows("x", "b", p, i) | rows("X", "d", q, j)
            verify(star, *different("x", "b", "d", p, i, "X", q, j), "xX")
            total += 1
            distinct += int(acyclic(path(p) | path(q)))

        p = "01234"[:n]
        for q in identify(m, p):
            if excluded(p, q):
                star = rows("x", "y", p, i) | rows("X", "y", q, j)
                verify(star, *same("x", p, i, "X", q, j), "xX")
                total += 1
                common += int(acyclic(path(p) | path(q)))

    require((total, distinct, common) == (2426, 84, 454), "double count")
    print(f"Checked {total} two-path identifications in Section 6, including "
          f"{distinct} + {common} with acyclic union.")


def controls():
    star = rows("x", "y", "123", 0)
    pack = family("x12 x3a")
    paid = family("12 3a xa xy 23")
    verify(star, pack, paid, "xy", -1)
    bad = [
        (pack, paid, 0, ()),
        (pack, paid - {"12"}, -1, ()),
        (pack, paid - {"23"}, -1, ()),
        (pack, paid - {"xy"}, -1, ()),
        (pack, paid, -1, ["12"]),
        (family("x12 x2a"), paid, -1, ()),
        (family("x12 x34"), paid, -1, ()),
    ]
    for p, c, k, external in bad:
        try:
            verify(star, p, c, "xy", k, outside=external)
        except BadWitness:
            continue
        raise BadWitness("accepted altered witness")
    print(f"Rejected {len(bad)} changes to payments, budget, occupancy or packed rows.")


if __name__ == "__main__":
    single()
    double()
    controls()

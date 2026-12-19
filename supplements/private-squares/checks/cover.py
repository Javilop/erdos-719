"""Construct the cover in Theorem 1 for an explicitly supplied maximum packing.

Members and faces are frozensets of integers. The caller supplies maximal
cardinality. This implementation checks the packing, its inclusion-maximality,
the local private-member condition and the resulting cover by direct inclusion.
"""

from itertools import combinations


def rows_key(u):
    return tuple(sorted(u))


def faces(u):
    return [u - {c} for c in sorted(u)]


def touches(u, v):
    return len(u & v) >= len(u) - 1


def packing(rows):
    return all(not touches(u, v) for u, v in combinations(rows, 2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exchanges(family, packed):
    """Return all private moves and one orientation per private square partner."""
    require(packed and packed <= family, "expected a nonempty subfamily")
    k = len(next(iter(packed)))
    require(k >= 3 and all(len(u) == k for u in family), "invalid uniformity")
    face_owner = {}
    for u in packed:
        for f in faces(u):
            require(f not in face_owner, "rows share a face")
            face_owner[f] = u
    owners = {v: {face_owner[f] for f in faces(v) if f in face_owner}
              for v in family - packed}
    require(all(owners.values()), "packing is not maximal by inclusion")
    private = {u: [] for u in packed}
    partners = {u: {} for u in packed}
    for v in sorted(owners, key=rows_key):
        if len(owners[v]) == 1:
            u, = owners[v]
            private[u].append(v)
        elif len(owners[v]) == 2:
            u, w = owners[v]
            d = u & w
            require(len(d) == k - 2 and d < v < (u | w), "bad contact")
            other = d | ((u | w) - v)
            if owners.get(other) == owners[v] and w not in partners[u]:
                require(not touches(v, other), "a square's moves touch")
                partners[u][w] = partners[w][u] = (v, other)
    require(all(touches(v, w) for ps in private.values()
                for v, w in combinations(ps, 2)), "private pair enlarges packing")
    return private, partners


def counts(u, private, partners):
    """Compute p, q and A at a given row without any global optimizations."""
    k = len(u)
    p = {a: sum(a in v for v in private) + sum(a in w for w in partners)
         for a in u}
    q = {}
    for pair in combinations(u, 2):
        d = u - set(pair)
        tips = {next(iter(v - u)) for v in private if d <= v}
        q[d] = len(tips) + sum(d <= w for w in partners)
    eligible = {a for a in u if p[a] >= k}
    if k >= 4:
        for d in q:
            if q[d] >= k - 1:
                eligible.update(d)
    return p, q, eligible


def pair_top(options):
    answer = set()
    for i in range(0, len(options), 2):
        if i + 1 == len(options):
            answer.add(faces(options[i])[0])
        else:
            answer.add(options[i] & options[i + 1])
    return answer


def even_payments(u, private, packed):
    """Section 6 at a row with at least two private moves in even uniformity."""
    marks = {next(iter(u - v)) for v in private}
    tips = {next(iter(v - u)) for v in private}
    if len(marks) >= 2:
        require(len(tips) == 1, "inconsistent private tips")
        top = u | tips
        if len(marks) >= 3:
            return pair_top(faces(top))
        return {u - {a} for a in marks} | pair_top(
            [top - {a} for a in sorted(u - marks)])
    d, = marks
    h = u - {d}
    if len(tips) >= 3:
        return {h}
    require(len(tips) == 2, "expected two tips")
    safe = [a for a in sorted(h) if all(
        ((u - {a, b}) | tips) not in packed for b in h - {a})]
    require(safe, "no safe omission")
    return set(faces(u)) - {u - {safe[0]}}


def construct(family, packed):
    if not family and not packed:
        return set(), 0, {}
    private, partners = exchanges(family, packed)
    purchases, budget, eligibles = set(), 0, {}
    for u in packed:
        k = len(u)
        _, _, eligible = counts(u, private[u], partners[u])
        eligibles[u] = eligible
        cost = k - min(k - 1, len(eligible))
        if k % 2 == 0 and not eligible and len(private[u]) >= 2:
            cost = k - 1
            local = even_payments(u, private[u], packed)
        else:
            local = {u - {a} for a in u - eligible} or {faces(u)[0]}
        require(0 < len(local) <= cost, "incorrect local cost")
        require(any(f < u for f in local), "packed row uncovered")
        require(all(len(f) == k - 1 for f in local), "non-face purchase")
        purchases.update(local)
        budget += cost
    require(all(any(f <= v for f in purchases) for v in family),
            "uncovered member, check maximal cardinality")
    return purchases, budget, eligibles

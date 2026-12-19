"""Finite tests for Private squares in packing and covering. No external packages."""

from functools import lru_cache
from itertools import combinations, permutations, product
from typing import NamedTuple

from cover import construct, counts, even_payments, exchanges, faces, packing, require, touches


def row(*xs):
    return frozenset(xs)


def move(u, c, y):
    return (u - {c}) | {y}


class Choice(NamedTuple):
    row: frozenset
    partner: object
    moves: tuple


def choices(t, u, v, tips):
    # All choices retaining u's outside point and avoiding t, on a fixed universe.
    for c, y in product(u & t, tips):
        m = move(u, c, y)
        if not touches(m, v):
            yield Choice(u, None, (m,))
    for c, d in combinations(u & t, 2):
        for y, z in permutations(tips, 2):
            w = (u - {c, d}) | {y, z}
            m, n = move(u, c, y), move(u, d, z)
            if not any(touches(q, v) for q in (w, m, n)):
                yield Choice(u, w, (m, n))


def coexist(rows, proposals):
    # Test the joint packing and literal owner sets, without using the contact rule.
    packed = set(rows) | {c.partner for c in proposals if c.partner is not None}
    if not packing(packed):
        return False
    for c in proposals:
        expected = {c.row} if c.partner is None else {c.row, c.partner}
        if not packing(c.moves):
            return False
        for m in c.moves:
            if m in packed or {u for u in packed if touches(m, u)} != expected:
                return False
    return True


def transpositions(t, u, v, m, n):
    ai, = t - u
    aj, = t - v
    xi, = u - t
    xj, = v - t
    c, = u - m
    d, = v - n
    y, = m - u
    z, = n - v
    rule1 = y == z and c == aj and d == ai
    rule2 = y == xj and z == xi and c == d
    return rule1, rule2


def two_owners():
    t = row(0, 1, 2, 3)
    u, v = move(t, 0, 4), move(t, 1, 5)
    extra = set(range(6, 12))
    left = list(choices(t, u, v, extra | {5}))
    right = list(choices(t, v, u, extra | {4}))
    pairs = contacts = shared = first = second = rejected = 0
    for a in left:
        opposing = []
        for b in right:
            rules = set()
            for m, n in product(a.moves, b.moves):
                i, ii = transpositions(t, u, v, m, n)
                require((i or ii) == touches(m, n), "wrong transposition rule")
                if i:
                    rules.add(1)
                if ii:
                    rules.add(2)
                for q, w in ((m, b.partner), (n, a.partner)):
                    if w is not None:
                        # Two inside omissions and two outside tips of the move,
                        # each contained in the corresponding triple of the partner.
                        code_touch = (t - q <= t - w and q - t <= w - t)
                        require(code_touch == touches(q, w), "wrong partner code")
            if not coexist((u, v), (a, b)):
                continue
            pairs += 1
            same = a.partner is not None and a.partner == b.partner
            if same or rules:
                contacts += 1
                first += 1 in rules
                second += 2 in rules
                shared += same
                opposing.append(b)
        for b, c in combinations(opposing, 2):
            if b.partner is not None and b.partner == c.partner:
                continue  # the theorem counts only one orientation per partner
            rejected += 1
            require(not coexist((u, v), (a, b, c)), "one choice blocks two")
    require(min(first, second, shared) > 0, "missing conflict pattern")
    print(f"Two owners: {len(left)} x {len(right)} choices, {pairs} legal pairs, "
          f"{contacts} conflicts (I {first}, II {second}, shared {shared}).")
    print(f"Pairs of distinct opposing choices excluded by joint geometry: {rejected}.")


def exact_solver(members):
    """Maximum independent set in the contact graph, by deletion and inclusion."""
    adj = [sum(1 << j for j, v in enumerate(members) if touches(u, v))
           for u in members]

    @lru_cache(None)
    def optimum(mask):
        if mask == 0:
            return 0
        first = mask & -mask
        j = first.bit_length() - 1
        return max(optimum(mask ^ first), 1 + optimum(mask & ~adj[j]))

    return optimum


def maximum(family):
    return exact_solver(list(family))((1 << len(family)) - 1)


def small(k):
    ground = frozenset(range(k + 2))
    members = [ground - set(p) for p in combinations(ground, 2)]
    n = len(members)
    best = exact_solver(members)
    tested = saved = 0
    for m in range(1, len(ground) // 2 + 1):
        packed = {ground - {2 * j, 2 * j + 1} for j in range(m)}
        needed = sum(1 << j for j, q in enumerate(members) if q in packed)
        for mask in range(1 << n):
            if mask & needed != needed or best(mask) != m:
                continue
            family = {q for j, q in enumerate(members) if mask & (1 << j)}
            purchases, budget, _ = construct(family, packed)
            require(len(purchases) <= budget, "excess cost")
            tested += 1
            saved += budget < k * m
    print(f"k={k} on k+2 points: {tested} normalized inputs, "
          f"{saved} with a strict budget saving.")


def obstruction(split=False):
    t = row(0, 1, 2, 3)
    u = [move(t, i, 4 + i) for i in range(3)]
    p = {pair: 7 + 2 * j for j, pair in enumerate(combinations(range(3), 2))}
    family = {t} | set(u)
    packed = set(u)
    menus = [[] for _ in u]
    for i in range(3):
        others = [j for j in range(3) if j != i]
        for colour in (0, 1):
            tips = [p[tuple(sorted((i, j)))] + colour for j in others]
            if split and i == 0 and colour == 0:
                tips[0] = 20  # break one colour equality on one side
            w = row(3, 4 + i, *tips)
            packed.add(w)
            ms = tuple(move(u[i], j, y) for j, y in zip(others, tips))
            menus[i].append(ms)
            family.update(ms)
            family.add(w)
    return t, set(u), packed, family, menus


def two_colours():
    t, u, packed, family, menus = obstruction()
    require(len(family) == 22 and len(packed) == maximum(family) == 9, "bad example")
    private, partners = exchanges(family, packed)
    naive = set()
    for v in packed:
        if v in u:
            base = (v - t) | {3}
            require(counts(v, private[v], partners[v])[1][base] == 2, "wrong count")
            naive.update(f for f in faces(v) if base <= f)
        else:
            naive.update(faces(v))
    missed = {v for v in family if not any(f <= v for f in naive)}
    require(missed == {t}, "lowered threshold did not miss exactly T")
    for chosen in product(*menus):
        require(not packing([m for pair in chosen for m in pair]), "colouring exists")
    construct(family, packed)
    _, _, _, changed, _ = obstruction(split=True)
    require(maximum(changed) == 10, "broken equality did not enlarge packing")
    print("Two colours: 22 members, optimum 9, all 8 assignments fail, "
          "lowered threshold misses T, split example optimum 10.")


def shared_example():
    def q(s):
        return frozenset(map(int, s))

    packed = set(map(q, ("2345", "1346", "4567")))
    family = packed | set(map(q, ("1234", "3457", "2456", "3467", "1456")))
    require(maximum(family) == 3, "unexpected shared-partner optimum")
    _, partners = exchanges(family, packed)
    require(len(partners[q("4567")]) == 2, "shared partner not detected")
    _, changed = exchanges(family - {q("3457")}, packed)
    require(len(changed[q("4567")]) == 1, "incomplete square accepted")
    print("Shared partner: optimum 3, both squares present, incomplete square rejected.")


def tetrahedra():
    t = 8
    cores = set(range(t))
    zs = list(range(t, t + 4))
    family, packed = set(), set()
    sample = set()
    for d, e in enumerate(combinations(cores, 2)):
        ys = list(range(t + 4 + 4 * d, t + 8 + 4 * d))
        initial = {row(*e, z, y) for z, y in zip(zs, ys)}
        block = initial | {row(*e, a, b) for side in (zs, ys)
                           for a, b in combinations(side, 2)}
        family |= block
        packed |= initial
        if d == 0:
            sample = block
    require(maximum(sample) == 4 and len(packed) == 112, "wrong block optimum")
    shadow = {f for v in family for f in faces(v)}
    vertices = set().union(*family)
    recovered = set()
    for f in shadow:
        for y in vertices - f:
            q = f | {y}
            if all(g in shadow for g in faces(q)):
                recovered.add(q)
    require(recovered == family, "shadow closure failed")
    private, partners = exchanges(family, packed)
    require(all(not private[v] and len(partners[v]) == 3 for v in packed),
            "incorrect tetrahedron options")
    purchases, cost, eligibles = construct(family, packed)
    require(all(eligibles[v] == v & cores for v in packed), "unexpected eligible points")
    require(len(purchases) == cost == 2 * len(packed), "wrong tetrahedron budget")
    print(f"Eight cores: {len(vertices)} vertices, {len(shadow)} triples, "
          f"{len(recovered)} tetrahedra, {len(packed)} packed, {cost} purchases.")


def profiles():
    """Common-base, mixed, and varying-base tests with incidence checked on sets."""
    tested = 0
    for k in range(3, 10):
        u = frozenset(range(k))
        for mode in ("constant", "varying"):
            for n_private in ((0, 1, 2) if mode == "constant" else (0,)):
                width = k if mode == "varying" or k == 3 else k - 1
                family, packed = {u}, {u}
                for j in range(width - n_private):
                    d = 2 if mode == "constant" else 2 + j % (k - 2)
                    y, z = k + 2 * j, k + 2 * j + 1
                    w = (u - {1, d}) | {y, z}
                    packed.add(w)
                    family.update((w, move(u, 1, y), move(u, d, z)))
                for j in range(n_private):
                    family.add(move(u, 1, 4 * k + j))
                # Apart from U, each partner group contributes at most one row
                # unless both moves are used. Every bonus requires deletion 1.
                # A private move also requires 1. This bounds the packing by |M|.
                require(maximum(family) == len(packed), "profile optimum")
                _, _, a = construct(family, packed)
                expected = u - {1, 2} if mode == "constant" else {0}
                require(a[u] == expected, "profile eligibility")
                tested += 1
    print(f"Uniformities 3 through 9: {tested} exact common, mixed and varying-base tests.")


def mixed_lists():
    """Two concrete short-list tests. The supplied packing is meant to grow."""
    t = row(0, 1, 2, 3)
    owners = [move(t, i, 4 + i) for i in range(3)]

    def option(i, *steps):
        u = owners[i]
        ms = tuple(move(u, c, y) for c, y in steps)
        if len(steps) == 1:
            return Choice(u, None, ms)
        (c, y), (d, z) = steps
        w = (u - {c, d}) | {y, z}
        return Choice(u, w, ms)

    trials = [
        # The first private choices hit the two different options of list 0.
        [[option(0, (3, 5), (2, 8)), option(0, (2, 7), (3, 9))],
         [option(1, (3, 4)), option(1, (3, 10))],
         [option(2, (0, 7)), option(2, (0, 11))]],
        # The first private choice hits both short lists.
        [[option(0, (2, 5), (3, 7)), option(0, (2, 9), (3, 10))],
         [option(1, (0, 6), (3, 8)), option(1, (0, 11), (3, 12))],
         [option(2, (0, 5)), option(2, (0, 13))]],
    ]
    numbers = []
    for short, lists in enumerate(trials, 1):
        choices_here = sum(lists, [])
        require(coexist(owners, choices_here), "bad mixed-list geometry")
        packed = set(owners) | {c.partner for c in choices_here if c.partner}
        require(all(not touches(t, q) for c in choices_here for q in c.moves),
                "a proposed insertion hits T")
        for i, current in enumerate(lists):
            if i < short:
                tips = [y for c in current for q in c.moves for y in q - owners[i]]
                common = set.intersection(*(set(q) for c in current for q in c.moves))
                require(len(set(tips)) == len(tips) and common & (set(range(3)) - {i}),
                        "short-list conditions")
            else:
                require(touches(current[0].moves[0], current[1].moves[0]),
                        "private alternatives must touch")
        initial = [lst[0].moves[0] for lst in lists[short:]]
        require(packing(initial), "initial private choices not independent")
        sizes = [sum(packing(list(c.moves) + initial) for c in lst)
                 for lst in lists[:short]]
        require(sizes == ([0] if short == 1 else [1, 1]), "unexpected blocking")
        successes = 0
        for assignment in product(*lists):
            removed = set(owners) | {c.partner for c in assignment if c.partner}
            final = list(packed - removed) + [t] + [q for c in assignment for q in c.moves]
            if packing(final) and len(final) == len(packed) + 1:
                successes += 1
        require(successes > 0, "selection failed to augment")
        numbers.append(successes)
    print(f"One and two short lists: {numbers[0]} and {numbers[1]} augmenting "
          "assignments out of 8, respectively.")


def even_rows():
    for k in range(4, 13, 2):
        u, h = frozenset(range(k)), frozenset(range(k - 1))
        tips = {k, k + 1}
        packed = {u} | {((u - {j, j + 1}) | tips) for j in range(0, k - 2, 2)}
        family = packed | {h | {z} for z in tips}
        private, _ = exchanges(family, packed)
        purchases = even_payments(u, private[u], packed)
        require(set(faces(u)) - purchases == {u - {k - 2}}, "wrong book omission")
        require(maximum(family) == len(packed), "book optimum")
        construct(family, packed)

    u, v, w = row(0, 1, 2, 3), row(2, 3, 4, 5), row(1, 3, 4, 6)
    packed = {u, v, w}
    tips = {row(0, 1, 2, 4), row(0, 1, 2, 5)}
    safe, unsafe = move(u, 2, 4), move(u, 0, 4)
    other = move(v, 3, 0)
    family = packed | tips | {safe, unsafe, other}
    require(maximum(family) == 3, "isolation example optimum")
    private, _ = exchanges(family, packed)
    require(set(private[u]) == tips and private[v] == [other], "example privacy")
    local = even_payments(u, private[u], packed)
    require(any(f <= unsafe for f in local) and all(not f <= safe
            for f in local), "safe point")
    require(touches(other, row(0, 1, 2, 5)) and not touches(other, unsafe),
            "unsafe omission has no conflict")
    construct(family, packed)
    print("Even uniformities 4 through 12: 5 forced omissions, "
          "a wrong omission creates a private conflict.")


def input_controls():
    u, v = row(0, 1, 2, 3), row(0, 1, 2, 4)
    w, p = row(6, 7, 8, 9), row(0, 1, 3, 5)
    tests = [({u}, {v}), ({u, v}, {u, v}), ({u, w}, {u}),
             ({u, v, p}, {u}), ({u, row(1, 2)}, {u})]
    for family, packed in tests:
        try:
            construct(family, packed)
        except ValueError:
            continue
        raise RuntimeError("an invalid input passed")
    require(construct(set(), set()) == (set(), 0, {}), "empty family")
    print("Input controls: empty family accepted, 5 invalid inputs rejected.")


if __name__ == "__main__":
    two_owners()
    shared_example()
    mixed_lists()
    small(3)
    small(4)
    profiles()
    two_colours()
    tetrahedra()
    even_rows()
    input_controls()

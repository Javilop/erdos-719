"""Finite tests for the local product changes.  Python standard library only."""
from collections import Counter
from itertools import combinations, permutations, product


def need(statement, why):
    if not statement:
        raise ValueError(why)


def row(*args):
    return frozenset(args)


def touches(u, v):
    return len(u & v) >= 3


def move(u, c, tip):
    return u - row(c) | row(tip)


def pack(rows):
    return all(not touches(u, v) for u, v in combinations(rows, 2))


def groups(rows, pairs):
    """Check all contacts within and between the proposed positions."""
    return (pack(rows) and all(touches(u, v) and u != v for u, v in pairs)
            and all(pack([*rows] + list(choice)) for choice in product(*pairs)))


def tip_words(lengths):
    """Fresh tips are named by first appearance.  The other outside point is special."""
    def generate(history, fresh):
        pos = len(history)
        if pos == sum(lengths):
            yield history[:lengths[0]], history[lengths[0]:]
            return
        owner = int(pos >= lengths[0])
        for tip in [5 - owner] + list(range(6, fresh + 1)):
            if tip not in history[owner * lengths[0]:]:
                yield from generate(history + [tip], max(fresh, tip + 1))
    yield from generate([], 6)


def private(owners, partners, moves):
    """Check literal owner sets, allowing coincident partners."""
    packed = set(owners) | set(partners.values())
    if not pack(packed) or set(owners) & set(partners.values()):
        return False
    for (i, c, _), v in moves.items():
        expected = {owners[i], partners[i, c]}
        if v in packed or {u for u in packed if touches(u, v)} != expected:
            return False
    return True


def upgraded(original, removed, inserted, pairs, new_partner, target):
    """Treat the old pair's opposite end and the target as two new singles."""
    singles = list(original - set(removed)) + list(inserted) + [new_partner, target]
    need(len(singles) + len(pairs) == len(original) + 1, "wrong product size")
    need(len(pairs) >= 2, "too few new pairs")
    need(groups(singles, pairs), "new positions fail the intersection test")


def two():
    # 0,1 are single holes, 2 the paired hole, 3 the unowned hole.
    t = row(0, 1, 2, 3)
    u = [move(t, i, 4 + i) for i in range(2)]
    p = move(t, 2, 99)
    q = move(p, 0, 98)
    observed = Counter()
    for left, right in product(product((1, 2), repeat=2), product((0, 2), repeat=2)):
        held = [left, right]
        slot = {(i, c): 3 - i - held[i][c] for i, c in product(range(2), repeat=2)}
        lengths = [2 if x != y else 3 for x, y in held]
        for tips in tip_words(lengths):
            observed["patterns"] += 1
            partners, moves = {}, {}
            for i in (0, 1):
                a, b = tips[i][:2]
                d = a if lengths[i] == 2 else tips[i][2]
                # c=0 is lost.  At c=1 neither move touches T.
                for c, (z, r) in enumerate(((i, a), (b, d))):
                    base = row(held[i][c], 4 + i)
                    partners[i, c] = base | row(z, r)
                    moves[i, c, 3] = move(u[i], 3, z)
                    s = slot[i, c]
                    moves[i, c, s] = move(u[i], s, r)
            if not private(u, partners, moves):
                continue
            observed["legal"] += 1
            packed = set(u) | set(partners.values())
            need(groups(packed, [(p, q)]) and not touches(t, q), "old pair")
            need(all(not touches(v, p) and not touches(v, q)
                     for v in moves.values()), "outside X")
            conflicts = [(s, r) for s, r in product((3, slot[0, 1]), (3, slot[1, 1]))
                         if touches(moves[0, 1, s], moves[1, 1, r])]
            shared = partners[0, 1] == partners[1, 1]
            if not conflicts and not shared:
                continue
            need(not shared, "lost and surviving choices rule out contact by sharing")
            if conflicts == [(3, 3)]:
                observed["residual"] += 1
                need(held == [(1, 1), (0, 0)], "residual complements do not agree")
                for i in (0, 1):
                    tips3 = set().union(*(moves[i, c, 3] - u[i] for c in (0, 1)))
                    need(tips3 == u[1 - i] - u[i], "residual slot formula")
            else:
                observed["apart"] += 1
                if sum(lengths) < 6:
                    observed["mixed"] += 1
                need(len(conflicts) == 1, "two contacts without sharing a partner")
                slots = conflicts[0]
                i = 0 if slots[0] != 3 else 1
                j = 1 - i
                removed = u + [partners[i, 0], partners[i, 1], partners[j, 1]]
                inserted = [moves[j, 1, s] for s in (3, slot[j, 1])]
                pairs = [(partners[i, 0], moves[i, 0, slot[i, 0]]),
                         (partners[i, 1], moves[i, 1, 3])]
                upgraded(packed, removed, inserted, pairs, q, t)
    need(min(observed[k] for k in ("apart", "residual")) > 0,
         "two-owner test failed to exercise every branch")
    print("Two singles", dict(sorted(observed.items())))


def three():
    t = row(0, 1, 2, 3)
    u = [move(t, i, 4 + i) for i in range(3)]
    p = move(t, 3, 99)
    q = move(p, 0, 98)
    edges = list(combinations(range(3), 2))
    observed = Counter()
    # Along each edge the common tips of its two colours are distinct.
    # A tip can equal the outside point of the third owner, or a fresh point.
    for profile in product((-1, 0, 1), repeat=3):
        observed["patterns"] += 1
        moves, partners, tips = {}, {}, {}
        for (i, j), which in zip(edges, profile):
            k = 3 - i - j
            for c in range(2):
                tip = 4 + k if which == c else 7 + 2 * k + c
                tips[i, c, j] = tips[j, c, i] = tip
                moves[i, c, j] = move(u[i], j, tip)
                moves[j, c, i] = move(u[j], i, tip)
        for i, c in product(range(3), range(2)):
            partners[i, c] = row(3, 4 + i, *(
                tips[i, c, j] for j in range(3) if j != i))
        if not private(u, partners, moves):
            continue
        observed["legal"] += 1
        packed = set(u) | set(partners.values())
        need(groups(packed, [(p, q)]) and not touches(t, q), "old pair")
        need(all(not touches(v, p) and not touches(v, q)
                 for v in moves.values()), "outside X")
        options = [(i, j, k, c) for i, j, k in permutations(range(3))
                   for c in (0, 1)
                   if partners[i, c] != partners[j, c]
                   and partners[i, 1 - c] != partners[k, 1 - c]]
        if options:
            observed["apart"] += 1
            for i, j, k, c in options:
                removed = u + [partners[j, c], partners[k, 1-c],
                               partners[i, c], partners[i, 1-c]]
                inserted = [moves[j, c, i], moves[j, c, k],
                            moves[k, 1-c, i], moves[k, 1-c, j]]
                pairs = [(partners[i, c], moves[i, c, k]),
                         (partners[i, 1-c], moves[i, 1-c, j])]
                upgraded(packed, removed, inserted, pairs, q, t)
        else:
            observed["common"] += 1
            shared, = [c for c in (0, 1) if len({partners[i, c] for i in range(3)}) == 1]
            removed = u + list(partners.values())
            inserted = [moves[i, shared, (i + 2) % 3] for i in range(3)]
            pairs = [(partners[i, 1-shared], moves[i, 1-shared, (i + 1) % 3])
                     for i in range(3)]
            # The same partner occurs three times in 'removed' and is deleted once.
            upgraded(packed, removed, inserted, pairs, q, t)
    need(min(observed[k] for k in ("apart", "common")) > 0,
         "three-owner test failed to exercise every branch")
    print("Three singles", dict(sorted(observed.items())))


if __name__ == "__main__":
    two()
    three()

"""Small independent checks for One private step and face covers from rank five.
Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.

The proof of the interference bounds is direct. This script tries all
coarse difference-list shapes on an eight-point target with eight
exterior points and two classes. It imposes the stated size and own
point conditions but ignores availability in any particular family.
"""

from itertools import combinations

U = frozenset(range(16))
T = frozenset(range(8))
mains = [frozenset([0, 1]), frozenset([2, 3])]
inside = [mains[0] | {4}, mains[1] | {5}]
outside = [frozenset([x + 8 for x in group]) for group in inside]


def shapes(j):
    """For each abstract row store (delta,D,C)."""
    table = {}
    for size in (2, 3, 4):
        for d in combinations(sorted(T), size):
            D = frozenset(d)
            if not (D & inside[j]):
                continue
            if size > 2 and not mains[j] <= D:
                continue
            if size == 2 and not (D & mains[j]):
                continue
            for c in combinations(sorted(U - T), size):
                C = frozenset(c)
                if not C & outside[j]:
                    continue
                if size == 2 and not (D <= inside[j] or C <= outside[j]):
                    continue
                if size == 4 and len(C & outside[j]) < 2:
                    continue
                row = (T - D) | C
                table[row] = (size, D, C)
    return table


def near(row):
    yield row
    for x in row:
        for y in U - row:
            yield (row - {x}) | {y}


def cross():
    left, right = shapes(0), shapes(1)
    clashes = {}
    blockers = 0
    for row, (s, D, C) in left.items():
        for other in near(row):
            if other in right:
                t, F, G = right[other]
                clashes[s, t] = clashes.get((s, t), 0) + 1
                assert len(F - D) + len(C - G) <= 1
                if s == 2:
                    assert t == 3 and len(D & inside[0]) == 1
                    assert D - inside[0] <= mains[1]
                    assert F - mains[1] == D & inside[0]
                elif s == 3:
                    assert D - mains[0] <= mains[1]
                    if t == 2:
                        assert len(F & inside[1]) == 1
                        assert F - inside[1] <= mains[0]
                    else:
                        assert F - mains[1] <= mains[0]
                else:
                    assert t >= 3 and D & mains[1]
                    if t == 3 or D == F:
                        assert mains[1] <= D
                        assert F - mains[1] <= mains[0]
                    else:
                        assert C == G
                        assert len(C & outside[0]) == len(C & outside[1]) == 2
                        for e in G - outside[1]:
                            # In shape four the other point besides e is w.
                            assert G - outside[1] - {e} == (C & outside[0]) - {e}
            O, I = T - other, other - T
            if len(O) != 2:
                continue
            for ap in O - inside[0]:
                for bp in I - outside[0]:
                    blockers += 1
                    assert O - {ap} <= inside[0]
                    if s == 3:
                        assert D - mains[0] == {ap}
                    elif s == 2:
                        if D <= inside[0]:
                            assert C - outside[0] == {bp}
                        else:
                            assert D - inside[0] == {ap}
                    else:
                        raise AssertionError("an option touched size four")
    assert set(clashes) == {(2, 3), (3, 2), (3, 3), (3, 4), (4, 3), (4, 4)}
    print("difference shapes", len(left), len(right), "owner contacts", blockers)
    print("cross contacts", *("%d-%d=%d" % (i, j, clashes[i, j]) for i, j in sorted(clashes)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so all assertions are checked")
    cross()

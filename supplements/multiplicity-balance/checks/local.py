"""Finite checks for the balance argument. Javi Lopez with OpenAI Codex."""
from itertools import combinations, product

def need(ok):
    if not ok:
        raise AssertionError("failed local check")


def bits(x):
    while x:
        a = x & -x
        yield a
        x ^= a


def subset(x, y):
    return not (x & ~y)


def touch(x, y):
    return (x & y).bit_count() >= 3


def option_shape():
    # U = 0123 with base 012 and two tips 4,5. The tested contact
    # T replaces 0 by 4, leaving P=0125. Other names are fresh.
    row, first, left, target = 15, 23, 39, 30
    owners = witnesses = 0
    for extra in bits(255 & ~target):
        for drop in bits(target):
            v = target ^ drop ^ extra
            if any(touch(v, z) for z in (row, first, left)):
                continue
            owners += 1
            for y in bits(255 & ~v):
                for part in bits(v):
                    q = v ^ part ^ y
                    if touch(q, row) or touch(q, target) or not touch(q, left):
                        continue
                    witnesses += 1
                    need(extra == 32 and drop in (2, 4))
                    need(part == 8 and y == 1)
    need(witnesses == 2)
    print("double book owners and clashing witnesses:", owners, witnesses)

    # In the reciprocal case g=2, d=3, the bases are 012 and 245.
    # Check every subset of the four possible cross-contacts.
    u, v = 15, 60
    bases = [7, 52]
    rows = [u, v, 23, 39, 53, 54]
    links = [12 | i | j for i in (1, 2) for j in (16, 32)]
    paid = bases + [13, 14]
    for mask in range(16):
        family = rows + [t for i, t in enumerate(links) if mask & 1 << i]
        need(all(any(subset(f, t) for f in paid) for t in family))
        need(all(any(touch(a, b) for a, b in combinations(triple, 2))
                 for triple in combinations(family, 3)))
    need(any(not any(subset(f, t) for f in paid[:-1]) for t in links))
    print("reciprocal contact subsets: 16, omitted purchase rejected")


def assignments():
    pairs = list(combinations(range(4), 2))
    choices = list(product(range(3), repeat=4))
    # Each bit of an 81-bit integer is one simultaneous assignment.
    all_assignments = (1 << len(choices)) - 1
    uses = [[sum(1 << r for r, w in enumerate(choices) if w[i] == j)
             for j in range(3)] for i in range(4)]
    deleted = sum(uses, [])
    masks = []
    for t in range(3):
        for remove in combinations(deleted, t):
            surviving = all_assignments
            for m in remove:
                surviving &= ~m
            masks.append(surviving)
    pair_tests = [[all_assignments] + [
        all_assignments & ~(uses[i][j] & uses[k][j]) for j in range(3)
    ] for i, k in pairs]
    checked = 0
    for restrictions in product(*pair_tests):
        surviving = all_assignments
        for r in restrictions:
            surviving &= r
        for lists in masks:
            need(lists & surviving)
            checked += 1
    need(checked == 79 * 4**6)
    print("list systems with up to two deletions:", checked)

    # Nonempty lists {0}, {0,1}, all, all. Pair vetoes force 0,1,2,2
    # and then forbid the last common colour.
    surviving = uses[0][0] & ~uses[1][2]
    for group, veto in zip(pair_tests, [0, 0, 0, 1, 1, 2]):
        surviving &= group[veto + 1]
    need(not surviving)
    # With a single list {0} and the rest full, forbid 0 on each pair
    # involving position zero and both 1 and 2 on every other pair.
    surviving = uses[0][0]
    for pair, group in zip(pairs, pair_tests):
        surviving &= group[1] if 0 in pair else group[2] & group[3]
    need(not surviving)
    print("three missing alternatives and double vetoes rejected")


if __name__ == "__main__":
    option_shape()
    assignments()

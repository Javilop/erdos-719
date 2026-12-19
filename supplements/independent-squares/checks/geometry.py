"""Small independent checks on the coordinates in the proof."""
from itertools import combinations, permutations, product

from cover import domain_rows, faces, need, pay_pair, touches
from examples import square


R = frozenset
I = square("pq", "ac", "bd")
J = square("az", "bp", "ce")


def choose(universe, k):
    return [R(v) for v in combinations(sorted(universe), k)]


def normal_forms():
    # Keep D=pabc, i=pq|ac|bd. A second blocking domain uses abc,pac.
    d = R("pabc")
    inner = R("pqabcd")
    unused = R("ze")
    count = 0
    for a, c in permutations("ac"):
        for z, e in permutations((inner - d) | unused, 2):
            j = square(a+z, "bp", c+e)
            used = {u & d for u in domain_rows(j) if touches(u, d)}
            need(used == {R("abc"), R("pac")}, "wrong other contacts")
            if not any(touches(u, v) for u in domain_rows(I) for v in domain_rows(j)):
                need({z, e} == unused, "coincident symbol in the double")
                for t in (R("qabc"), R("pacd")):
                    here = [u for u in domain_rows(j) if touches(t, u)]
                    need(len(here) == 1, "second double in the slot or diagonal")
                count += 1
    need(count == 4, "number of normal forms")
    print("Double normal forms", count)


def witnesses(x, y, base):
    # Each helper row through a triple of its local uses at most one new point.
    verts = set.union({"r", "s"}, *base)
    ext = [u for u in choose(verts, 4) if not any(touches(u, v) for v in base)]
    xside = [u for u in ext if touches(u, x) and not touches(u, y)]
    yside = [u for u in ext if touches(u, y) and not touches(u, x)]
    return {(u, v) for u in xside for v in yside if touches(u, v)}


def table():
    base = domain_rows(I)
    ll = witnesses(R("pabc"), R("qbcd"), base)
    need(ll == {(R("abc"+r), R("bcd"+r)) for r in "rs"}, "local pair")
    base |= domain_rows(J)
    far = ("qabd", "zcpe")
    near = ("qbcd", "zbce")
    expected = {
        (False, False): set(),
        (True, False): {(R("bcde"), R("zcde"))},
        (False, True): {(R("qbde"), R("bcde"))},
        (True, True): {(R("bcd"+r), R("bce"+r)) for r in "rs"},
    }
    for flags, want in expected.items():
        x, y = [R((near if n else far)[k]) for k, n in enumerate(flags)]
        keep = (R("pqad" if flags[0] else "pqcd"),
                R("azep" if flags[1] else "azeb"))
        pack = (x, y, R("pabc"), *keep)
        need(all(not touches(u, v) for u, v in combinations(pack, 2)), "not a packing")
        got = witnesses(x, y, base)
        need(got == want, "unexpected helpers")
        for u, v in got:
            for a, b in ((u, v), (v, u)):
                for z in a & b:
                    buy = pay_pair(a, b, a - {z})
                    need(all(any(f <= t for f in buy)
                             for t in choose(a | b | {"x"}, 4)
                             if touches(t, a) and touches(t, b)), "pair prescription")
    print("Ordered helper pairs including the two fresh symbols", len(ll),
          *(len(u) for u in expected.values()))


def priorities():
    # The tips are b,z. Any two intersecting two-subsets of the common
    # triple give a shared face containing both tips.
    h = R("cde")
    for u, v in product(choose(h, 2), repeat=2):
        need(u & v, "disjoint marker pairs")
    sh = {f for u in domain_rows(J) for f in faces(u)}
    need(R("bzc") in sh and R("bze") in sh, "missing priority faces")
    need("z" in J[0] and "b" in J[1] | J[2], "wrong priority orientation")
    print("Priority orientation and the nine possible overlaps")


if __name__ == "__main__":
    normal_forms()
    table()
    priorities()

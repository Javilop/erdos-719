"""Finite steps for 'A density bound for arbitrary families of triples'.
Javi Lopez with OpenAI Codex (GPT-6). MIT license. Python 3.10+.
This verifier works directly with sets of triples and pairs. It does not import
the matching search that produced the order-seven certificates.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import re


class Failure(Exception):
    pass


def check(condition, message):
    if not condition:
        raise Failure(message)


def row(*points):
    return frozenset(points)


def pairs(points):
    return frozenset(map(frozenset, combinations(points, 2)))


@cache
def labels(triple):
    return pairs(triple)


def decode(s):
    return frozenset(frozenset(int(c, 16) for c in word) for word in s.split())


def local(centres, forced, possible, packed, cover):
    """Check all neighbours inside and outside the indicated centres."""
    check(packed and packed <= forced <= possible, "packing is not guaranteed")
    check(all(len(t) == 3 for t in packed), "incomplete packed row")
    check(all(len(e) == 2 for e in cover), "incomplete paid pair")
    check(len(cover) <= 2 * len(packed), "budget")
    used = frozenset().union(*(labels(t) for t in packed))
    check(len(used) == 3 * len(packed), "packing repeats a pair")
    check(all(e & centres or e in cover for e in used), "external pair")
    for t in possible:
        check(not (labels(t) & used) or (labels(t) & cover), "uncovered neighbour")
    return used


# The order-seven check. Low point 7, degree-seven point 8. The common
# vertices are D={0,...,d-1}, and O={d,...,5}. The extra vertex is either
# absent (n), inside O (i) or outside (o). The final digit gives the number
# of missing disjoint pairs inside D.
B_EDGES = tuple(sorted(pairs(range(6)), key=lambda e: tuple(sorted(e))))
B_ROWS = tuple(e | {8} for e in B_EDGES)
B_MAX = (1 << len(B_EDGES)) - 1
XY = row(7, 8)
PROFILE_COUNTS = {
    "3i0": 4, "3i1": 0, "3o0": 32, "3o1": 8,
    "4n0": 13, "4n1": 1, "4n2": 1,
    "4i0": 0, "4i1": 0, "4i2": 0,
    "4o0": 20, "4o1": 0, "4o2": 1,
    "5n0": 0, "5n1": 0, "5n2": 0,
}


def data(key):
    d = int(key[0])
    D = frozenset(range(d))
    O = frozenset(range(6)) - D
    extra = {"i": {d}, "o": {6}, "n": set()}[key[1]]
    missing = frozenset(row(2*i, 2*i+1) for i in range(int(key[2])))
    A = pairs(D | extra) - missing
    forced = {e | {7} for e in A} | {XY | {i} for i in D}
    return D, O, missing, forced


def matching(edges):
    return len(set().union(*edges)) == 2 * len(edges)


def table(key, B):
    """The necessary conditions displayed in the article."""
    D, O, missing, _ = data(key)
    if not all(row(u, v) in B for u in D for v in O):
        return False
    inside = B & pairs(D)
    absent = pairs(D) - B
    outer = B & pairs(O)
    if key == "3o0":
        return len(outer) >= 2
    if key == "3i0":
        return len(absent) <= 1 and pairs(O) - B == {O - {3}}
    if key == "3o1":
        return inside <= missing and len(outer) >= 2
    perfect = len(inside) == 2 and matching(inside)
    if key == "4n0":
        return not outer and (perfect or matching(absent))
    if key in {"4n1", "4n2", "4o2"}:
        return not outer and perfect and missing <= inside
    if key == "4o0":
        return matching(absent)
    return False


def submasks(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def degree_seven():
    rules = defaultdict(list)
    cert = Path(__file__).with_name("degree7.cert")
    for line in cert.read_text(encoding="ascii").splitlines():
        left, right = line.split(" / ")
        key, packed = left.split(" ", 1)
        check(key in PROFILE_COUNTS or key in "345" and len(key) == 1, "unknown key")
        rules[key].append((decode(packed), decode(right)))

    for key, n in PROFILE_COUNTS.items():
        fixed = data(key)[-1]
        covered = bytearray(B_MAX + 1)
        for packed, cover in rules[key[0]] + rules[key]:
            variable = packed - fixed
            check(variable <= set(B_ROWS), "invented row")
            forced = fixed | variable
            used = local(XY, forced, forced, packed, cover)
            need = block = 0
            for i, t in enumerate(B_ROWS):
                if t in variable:
                    need |= 1 << i
                if labels(t) & used and not labels(t) & cover:
                    block |= 1 << i
            check(not need & block, "inconsistent certificate")
            for free in submasks(B_MAX ^ (need | block)):
                covered[need | free] = 1

        survivors = [i for i, flag in enumerate(covered) if not flag]
        check(len(survivors) == n, "order-seven count " + key)
        for mask in survivors:
            B = {e for i, e in enumerate(B_EDGES) if mask >> i & 1}
            check(table(key, B), "order-seven table " + key)
    print("Order seven:", sum(map(len, rules.values())), "certificates,",
          len(PROFILE_COUNTS) * (B_MAX+1), "graphs,",
          sum(PROFILE_COUNTS.values()), "unexcluded labelled profiles.")


# The order-eight check. W={0,...,4}, y=5, x_i=6,7,8.
W = frozenset(range(5))
LOWS = (6, 7, 8)
CENTRES = row(5, *LOWS)
SYSTEMS = (("012", "034", "01234"), ("012", "034", "0123"),
           ("012", "034", "1234"), ("012", "1234", "0234"))


def profiles(systems, first=9):
    if not systems:
        yield ()
        return
    S = systems[0]
    extra = [None] if len(S) >= 4 else []
    if len(S) < 5:
        extra += sorted(W - S) + list(range(9, first+1))
    for z in extra:
        V = S | ({z} if z is not None else set())
        for M in combinations(pairs(S), len(S)//2):
            if not matching(M):
                continue
            for tail in profiles(systems[1:], first + (z == first)):
                yield ((V, pairs(V) - set(M)),) + tail


@cache
def options(S, V, A, t):
    result = []
    check(len(V) in {4, 5} and t in S <= V, "invalid low link")
    for J in combinations(A, len(V)-3):
        if not matching(J) or any(t in e for e in J):
            continue
        omit = (S & J[0]) if len(J) == 1 else set()
        result.append((frozenset(J), W - omit))
    return result


@cache
def assignments(S, e):
    return [t for t in permutations(W-e) if all(u in s for s, u in zip(S, t))]


def find_eight(S, profile, e):
    for t in assignments(S, e):
        choices = [options(s, V, A, u) for s, (V, A), u in zip(S, profile, t)]
        for (J, I), (K, JQ), (L, KQ) in product(*choices):
            edges = J | K | L | {e}
            good = I & JQ & KQ
            if len(edges) == 1 + len(J) + len(K) + len(L) and good:
                return t, (J, K, L), min(good)


def check_eight(S, profile, e, witness):
    t, matchings, q = witness
    forced = {e | {5}}
    possible = {f | {5} for f in pairs(W)}
    packed = {e | {5}}
    cover = {e} | {row(5, p) for p in W - {q}}
    for x, u, s, (V, A), J in zip(LOWS, t, S, profile, matchings):
        check(len(J) == len(V)-3, "order-eight matching size")
        shared = {row(x, 5, p) for p in s}
        forced |= shared | {f | {x} for f in A}
        # Even the artificially omitted edges are allowed in the cover check.
        possible |= shared | {f | {x} for f in pairs(V)}
        packed |= {row(5, x, u)} | {f | {x} for f in J}
        f = next(f for f in J if q not in f & s)
        cover |= set(J) | {row(x, p) for p in V - f}
    local(CENTRES, forced, possible, packed, cover)


def degree_eight():
    totals = Counter()
    paper = (Path(__file__).resolve().parents[1] / "paper.tex").read_text(encoding="utf-8")
    successes = 0
    for words in SYSTEMS:
        subtotal = Counter()
        S = tuple(frozenset(map(int, word)) for word in words)
        for p in profiles(S):
            bad = set()
            for e in pairs(W):
                witness = find_eight(S, p, e)
                if witness:
                    check_eight(S, p, e, witness)
                    successes += 1
                else:
                    bad.add(e)
                    check(bool(assignments(S, e)), "no transversal after deleting pair")
            check(len(bad) <= 3, "too many remaining edges")
            check(len(bad) < 3 or not matching(bad), "three disjoint remaining edges")
            subtotal[len(bad)] += 1
        table = next(line for line in paper.splitlines() if line.startswith("$" + ",".join(words) + "$"))
        counts = tuple(int(x.replace(",", "")) for x in table.split("\\\\")[0].split("&")[1:])
        check(counts == (sum(subtotal.values()),) + tuple(subtotal[i] for i in range(4)), "order-eight table")
        totals += subtotal
    check(totals == Counter({0:4248, 1:52, 2:43, 3:4}), "order-eight counts")
    print("Order eight:", sum(totals.values()), "profiles,", successes, "direct reductions.")
    print("Profiles by number of remaining edges:", [totals[i] for i in range(4)])


# Table for the three specified centres. The digit a denotes the point 10.
LOCAL = [
    ("012 034 146 157 237 256", "01 05 15 16 17 23 24 34 37 46 56 57"),
    ("025 034 136 157 237 246", "01 02 05 12 15 25 34 36 37 46 47 57"),
    ("012 034 146 158 237 256", "05 12 14 17 23 27 34 37 46 56 58 68"),
    ("024 035 137 146 158 238 259", "03 05 14 16 17 2a 24 29 35 37 38 46 58 59"),
]


def synchronize():
    base = Path(__file__).resolve().parents[1]
    source = (base / "paper.tex").read_text(encoding="utf-8")
    displayed = source.split(r"\newsec{11}", 1)[1].split(r"\bottomrule")[0]
    tab = displayed.split(r"\midrule", 1)[1]
    values = [" ".join(x.replace("\\", " ").split()) for x in re.findall(r"\$([\\ 0-9a]+)\$", tab)]
    check(values == [v for pair in LOCAL for v in pair], "three-centre article mismatch")

    lean = (base / "lean" / "ThreeCentres.lean").read_text(encoding="utf-8")
    data = [x.strip() for x in lean.splitlines() if x.startswith("    [[")]
    def format_lean(words):
        cmap = {"9": "i", "a": "j"}
        return "[" + ",".join("[" + ",".join(cmap.get(c, c) for c in word) + "]"
                              for word in words.split()) + "]"
    check(data == [format_lean(v) for v in values], "three-centre Lean mismatch")


def small_table():
    count = 0
    K = frozenset(range(1, 6))
    for case, (p, c) in enumerate(LOCAL):
        missing = [("", "13", "35"), ("12",), ("13 24",), ("12", "12 34")][case]
        for word in missing:
            base = {e | {0} for e in pairs(K) - decode(word)}
            substitutions = [(9, 10)] if case != 3 else [
                (i, j) for i in [6, 7, 9] for j in [6, 7, 10] if i != j]
            for i, j in substitutions:
                rename = {9:i, 10:j}

                def lift(text):
                    return {frozenset(rename.get(t, t) for t in f) for f in decode(text)}

                forced = base.copy()
                possible = base.copy()
                for y in (1, 2):
                    neighbours = K - {y}
                    if case == 2:
                        neighbours -= {y + 2}
                    if case == 3:
                        neighbours -= {1, 2}
                    R = {6, 7} if case < 2 else {6, 7, 8}
                    if case == 3 and y == 2:
                        R = {8, i, j}
                    forced |= {row(y, a, b) for a in neighbours for b in R}
                    possible |= {e | {y} for e in pairs(neighbours | R)
                                 if case >= 2 or e != R}
                local(row(0, 1, 2), forced, possible, lift(p), lift(c))
                count += 1
    check(count == 19, "small table")
    print("Three-centre witnesses:", count, "labellings.")


def sensitivity():
    count = 0

    def reject(task):
        nonlocal count
        try:
            task()
        except Failure:
            count += 1
        else:
            raise Failure("negative control accepted")

    # A single packed triple inside a two-centre problem.
    centres = row(7, 8)
    pack = decode("018")
    paid = decode("01 78")
    ambient = decode("018 078 178")
    local(centres, pack, ambient, pack, paid)
    reject(lambda: local(centres, pack, ambient, set(), paid))
    reject(lambda: local(centres, pack, ambient, pack, paid | decode("28")))
    reject(lambda: local(centres, pack, ambient, pack, decode("08 78")))
    reject(lambda: local(centres, pack, ambient, pack, decode("01 18")))
    reject(lambda: local(centres, set(), ambient, pack, paid))
    reject(lambda: local(centres, ambient, ambient, ambient, paid))
    reject(lambda: local(centres, pack, ambient | decode("028"), pack, paid))
    reject(lambda: local(centres, pack, ambient, pack, decode("0 78")))

    # Break the two-contact certificate in row B of the three-centre table.
    # Dropping 12 leaves the permitted row 126 unpaid.
    p, c = LOCAL[1]
    LOCAL[1] = p, c.replace("12 ", "")
    reject(small_table)
    LOCAL[1] = p, c

    # A malformed order-eight witness that specifies only one extra row
    # at a centre whose link has order six.
    S = tuple(frozenset(map(int, word)) for word in SYSTEMS[0])
    profile = next(profiles(S))
    e = row(0, 1)
    t, J, q = find_eight(S, profile, e)
    check_eight(S, profile, e, (t, J, q))
    short = J[:2] + (frozenset([next(iter(J[2]))]),)
    # The cardinality alone disqualifies this as a witness of the kind used.
    reject(lambda: check_eight(S, profile, e, (t, short, q)))

    check(count == 10, "negative-control count")
    print("Negative controls rejected:", count)


if __name__ == "__main__":
    synchronize()
    degree_seven()
    degree_eight()
    small_table()
    sensitivity()

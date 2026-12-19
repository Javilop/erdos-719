"""Construct a cover given a product with the maximum possible number of pairs.

Inputs are collections of frozensets of integers.  The caller supplies both
optimality assumptions.  Local data and the resulting cover are checked.
"""
from collections import Counter, defaultdict
from itertools import combinations


def need(ok, message):
    if not ok:
        raise ValueError(message)


def key(u):
    return tuple(sorted(u))


def faces(u):
    return [u - {c} for c in sorted(u)]


def touches(u, v):
    return len(u & v) >= 3


def menus(family, singles, pairs):
    """Use one orientation of each square. Check the original product and X."""
    need(all(len(v) == 4 for v in family), "expected four-sets")
    need(singles <= family, "invalid singles")
    ends = set()
    for p, q in pairs:
        need(p in family and q in family and p != q and touches(p, q), "invalid pair")
        need(not {p, q} & ends and not {p, q} & singles, "repeated position")
        need(all(not touches(a, b) for a in (p, q) for b in ends | singles),
             "contact between positions")
        ends.update((p, q))
    owner = {}
    for u in singles:
        for f in faces(u):
            need(f not in owner, "single contact")
            owner[f] = u
    x = {v for v in family if all(not touches(v, p) for p in ends)}
    cargo = {v: {owner[f] for f in faces(v) if f in owner} for v in x - singles}
    need(all(len(r) >= 2 for r in cargo.values()), "extra private or ownerless member")
    choices = {u: defaultdict(dict) for u in singles}
    for v in sorted(cargo, key=key):
        if len(cargo[v]) != 2:
            continue
        u, w = cargo[v]
        d = u & w
        opposite = d | ((u | w) - v)
        if cargo.get(opposite) == cargo[v] and w not in choices[u][d]:
            need(len(d) == 2 and not touches(v, opposite), "invalid square")
            choices[u][d][w] = choices[w][d][u] = (v, opposite)
    return choices, owner


def initial(u, menu):
    """Return local type, initial purchases, optional exception and slot map."""
    if any(len(partners) >= 2 for partners in menu.values()):
        need(len(menu) == 1, "other base at a repeated base")
        d, = menu
        pay = {u - {c} for c in u - d}
        if len(menu[d]) >= 3:
            return "rich", pay, set(), None
        slot = {c: set() for c in u - d}
        for moves in menu[d].values():
            for v in moves:
                c, = u - v
                z, = v - u
                slot[c].add(z)
        need(len(set.union(*slot.values())) == 4, "overlapping square tips")
        return "double", pay, set(), slot
    deg = Counter(c for base in menu for c in base)
    high = {c for c in u if deg[c] >= 2}
    if not high:
        return "full", set(faces(u)), set(), None
    if len(high) == 1:
        x, = high
        pay = set(faces(u)) - {u - {x}}
        if deg[x] == 3:
            need(len(menu) == 3, "extra base on a star")
            return "star", pay, set(), None
        need(len(menu) == 2, "wrong two-edge path")
        y, = set.intersection(*(set(next(iter(menu[d])) - u) for d in menu))
        return "path", pay, {(u - {x}) | {y}}, None
    need(len(high) == 3 and len(menu) == 3, "invalid simple base graph")
    y, = set.intersection(*(set(next(iter(menu[d])) - u) for d in menu))
    v, w, z = [(u - {a}) | {y} for a in sorted(high)]
    return "triangle", {frozenset(high), v & w, w & z}, set(), None


def components(adjacency):
    seen = set()
    for start in sorted(adjacency, key=key):
        if start in seen:
            continue
        classes = ({start}, set())
        work = [(start, 0)]
        seen.add(start)
        while work:
            u, c = work.pop()
            need(len(adjacency[u]) <= 2, "degree above two")
            for v in adjacency[u]:
                need(v not in classes[c], "odd cycle")
                if v not in seen:
                    seen.add(v)
                    classes[1 - c].add(v)
                    work.append((v, 1 - c))
        yield classes


def audit_exceptions(path_targets, paid, present, singles, pairs):
    """Proposition 6, after row purchases and before graph or end prescriptions."""
    requests = defaultdict(set)
    for u, t in path_targets.items():
        if t not in present or not paid.isdisjoint(faces(t)):
            continue
        if any(touches(t, p) and touches(t, q) for p, q in pairs):
            continue
        others = [v for v in singles if v != u and touches(v, t)]
        ends = [v for pair in pairs for v in pair if touches(v, t)]
        need(len(others) + len(ends) == 1, "wrong number of exception contacts")
        if others:
            need(path_targets.get(others[0]) == t, "unmatched exception")
        else:
            p, = ends
            requests[p].add((t & p, t - p))
    for group in requests.values():
        need(len({b for b, _ in group}) == 1 or len({w for _, w in group}) == 1,
             "dispersed requests at an end")


def construct(family, singles, pairs):
    """Return the covering triples, charged budget and counts for each term."""
    choices, owner = menus(family, singles, pairs)
    paid, exceptions, slots = set(), set(), {}
    counts = Counter()
    path_targets = {}
    for u in singles:
        typ, pay, exc, data = initial(u, choices[u])
        counts[typ] += 1
        need(all(len(f) == 3 for f in pay), "not a face")
        paid.update(pay)
        exceptions.update(exc)
        if exc:
            path_targets[u], = exc
        if data:
            slots[u] = data
    audit_exceptions(path_targets, paid, family, singles, pairs)
    for p, q in pairs:
        h = p & q
        a = min(h)
        # One arbitrary end request.  The other two sides share a triple.
        paid.update((h, p - {a}, (p ^ q) | {a}))
    remaining = {t for t in family if paid.isdisjoint(faces(t))}
    graph = {u: set() for u in slots}
    for t in remaining - exceptions:
        owned = {owner[f] for f in faces(t) if f in owner}
        need(len(owned) == 2 and owned <= slots.keys(), "wrong residual owners")
        u, v = owned
        need(slots[u].keys() == slots[v].keys() == u & v, "different complements")
        need(any(slots[u][w] == v - u and slots[v][w] == u - v for w in slots[u]),
             "no common slot")
        graph[u].add(v)
        graph[v].add(u)
        counts["residual"] += 1
    for a, b in components(graph):
        if len(a) != len(b):
            counts["odd paths"] += 1
        for u in min((a, b), key=len):
            paid.update(u - {x} for x in u - slots[u].keys())
    pending = {t for t in remaining if paid.isdisjoint(faces(t))}
    need(pending <= exceptions, "residual graph did not suffice")
    while pending:
        freq = Counter(f for t in pending for f in faces(t))
        best = min(freq, key=lambda f: (-freq[f], key(f)))
        paid.add(best)
        counts["extra"] += 1
        pending = {t for t in pending if not best <= t}
    budget = (3 * (len(singles) + len(pairs)) + counts["full"] + counts["extra"]
              - counts["rich"] - counts["odd paths"])
    need(len(paid) <= budget, "over budget")
    need(all(not paid.isdisjoint(faces(t)) for t in family), "incomplete cover")
    return paid, budget, counts

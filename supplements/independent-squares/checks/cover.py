"""Pay for independent squares in a product with the largest pair count."""
from collections import Counter, defaultdict
from itertools import combinations, product
from typing import NamedTuple


def need(test, why):
    if not test:
        raise ValueError(why)


def row(*a):
    return frozenset(a)


def key(u):
    return tuple(sorted(u))


def faces(u):
    return [u - {i} for i in sorted(u)]


def touches(x, y):
    return len(x & y) >= 3


def domain_rows(domain):
    k, a, b = domain
    return {k | row(x, y) for x, y in product(a, b)}


class Side(NamedTuple):
    i: int
    colour: int
    slot: int
    slot_label: frozenset
    diagonal_label: frozenset
    target: frozenset


def sides(domain, i):
    k, a, b = domain
    for d, e in ((a, b), (b, a)):
        for y in e:
            s, = e - {y}
            for p in k:
                yield Side(i, p, s, d | {y}, d | {p}, d | {y, p})


def adjacent(domains, a, b):
    return (a.i == b.i and a.colour != b.colour and
            ((a.slot in domains[a.i][1]) != (b.slot in domains[a.i][1])))


def inspect(family, singles, pairs, domains):
    """Check the offered groups and determine the remaining targets."""
    need(all(len(v) == 4 for v in family), "not a family of four-sets")
    paid = set()
    groups = []
    end_of = {}
    for u in singles:
        groups.append([u])
        paid.update(faces(u))
    for j, (p, q) in enumerate(pairs):
        need(touches(p, q) and p != q, "invalid paired position")
        groups.append([p, q])
        for end in (p, q):
            for f in faces(end):
                if f != p & q:
                    end_of[f] = (j, end)
    for k, a, b in domains:
        need(len(k) == len(a) == len(b) == 2 and len(k | a | b) == 6,
             "invalid square coordinates")
        groups.append(domain_rows((k, a, b)))
        paid.update(k | {x} for x in a | b)
    for g in groups:
        need(all(v in family for v in g), "missing offered row")
    for g, h in combinations(groups, 2):
        need(all(not touches(u, v) for u, v in product(g, h)),
             "contact between groups")
    pending = {t for t in family if paid.isdisjoint(faces(t)) and
               all(not (touches(t, p) and touches(t, q)) for p, q in pairs)}
    owners = defaultdict(list)
    for i, d in enumerate(domains):
        for s in sides(d, i):
            if s.target in pending:
                owners[s.target].append(s)
    return paid, end_of, owners, pending


def initial(family, singles, pairs, domains):
    paid, end_of, owners, pending = inspect(family, singles, pairs, domains)
    need(pending == set(owners), "unblocked target")
    locals_, doubles = [], []
    for t, os in sorted(owners.items(), key=lambda item: key(item[0])):
        need(len(os) in (1, 2), "too many blocking squares")
        if len(os) == 1:
            s, = os
            need(any(f in end_of for f in faces(t)), "local without a paired contact")
            locals_.append(s)
        else:
            doubles.append(tuple(os))
    return paid, end_of, locals_, doubles


def conflicts(domains, edge, locals_):
    """List opposing locals for each incidence of a double."""
    vertices = []
    for side, other in (edge, reversed(edge)):
        opposing = [s for s in locals_ if adjacent(domains, s, side)]
        marked, = domains[other.i][0] & side.target
        vertices.append((opposing, marked))
    return vertices


def mixed(domains, edge, locals_):
    """If active on both ends, return the opposing local and direction at each."""
    data = conflicts(domains, edge, locals_)
    if any(not group for group, _ in data):
        return None
    need(all(len(group) == 1 for group, _ in data), "nonunique opposing local")
    match = [(group[0], group[0].slot == marker) for group, marker in data]
    need(any(near for _, near in match), "two far locals")
    return match


def prescribe(domains, end_of, locals_, doubles):
    diag = {(u.i, u.diagonal_label) for edge in doubles for u in edge}
    slots = {(u.i, u.slot) for edge in doubles for u in edge}
    need(len(diag) == len(slots) == 2 * len(doubles), "duplicate double label")
    exposed = {u for u in locals_ if (u.i, u.diagonal_label) in diag}
    requests = {}
    for u in exposed:
        f = u.slot_label
        need(f in end_of, "exposed label outside pairs")
        pos = end_of[f]
        need(requests.setdefault(pos, f) == f, "distinct requests on one end")
    priority = {}
    for edge in doubles:
        match = mixed(domains, edge, locals_)
        if match and sum(near for _, near in match) == 1:
            u, = [s for s, near in match if near]
            if u in exposed:
                j, pos = end_of[u.slot_label]
                need(priority.setdefault(j, pos) == pos, "priorities on both ends")
    selected = {}
    for (j, pos), f in sorted(requests.items(), key=lambda item: key(item[1])):
        if j not in selected or priority.get(j) == pos:
            selected[j] = f
    return selected, exposed, len(priority)


def pay_pair(p, q, prescribed):
    h = p & q
    v, = h - prescribed
    need(prescribed in (p - {v}, q - {v}), "wrong prescription")
    return {h, prescribed, (p ^ q) | {v}}


def assign(domains, edge, locals_, exposed):
    """Return one endpoint of the double."""
    data = conflicts(domains, edge, locals_)
    for side, (group, _) in zip(edge, data):
        if not group:
            return side, "free"
    match = mixed(domains, edge, locals_)
    for side, (s, near) in zip(edge, match):
        if near and s not in exposed:
            need(not any(adjacent(domains, s, v) for v in locals_),
                 "near local already has a mixed edge")
            return side, "near"
    raise ValueError("no valid assignment")


def pay_two(rows):
    if not rows:
        return set()
    first = min(rows, key=key)
    for f in faces(first):
        if all(f <= t for t in rows):
            return {f}
    for f in faces(first):
        rest = [t for t in rows if not f <= t]
        for g in faces(rest[0]):
            if all(g <= t for t in rest):
                return {f, g}
    raise ValueError("two faces do not suffice")


def construct(family, singles, pairs, domains):
    """The caller supplies the two optimality assumptions."""
    paid, end_of, locals_, doubles = initial(family, singles, pairs, domains)
    selected, exposed, priority = prescribe(domains, end_of, locals_, doubles)
    count = Counter(locals=len(locals_), doubles=len(doubles), exposed=len(exposed),
                    priority=priority)
    for j, (p, q) in enumerate(pairs):
        f = selected.get(j, p - {min(p & q)})
        paid.update(pay_pair(p, q, f))
    remaining = [s for s in locals_ if paid.isdisjoint(faces(s.target))]
    count["retained"] = len(remaining)
    assigned = [{s.target for s in remaining if s.i == i} for i in range(len(domains))]
    for edge in doubles:
        side, reason = assign(domains, edge, remaining, exposed)
        count[reason] += 1
        assigned[side.i].add(side.target)
    for rows in assigned:
        paid.update(pay_two(rows))
    budget = 4*len(singles) + 3*len(pairs) + 6*len(domains)
    need(len(paid) <= budget, "cover over budget")
    need(all(not paid.isdisjoint(faces(t)) for t in family), "incomplete cover")
    return paid, budget, count

"""The shadow estimate and the constructive alternative for short contact cycles."""
from collections import defaultdict
from itertools import combinations

from circuits import components, faces, need, paid, shadow, touch, valid
from pairing import matching


def key(t):
    return tuple(sorted(t))


def shadow_cover(family):
    """Cover a uniform family with multiplicity at most two at every facet."""
    if not family:
        return set(), 0
    rows = sorted(family, key=key)
    k = len(rows[0])
    need(k >= 2 and all(len(t) == k for t in rows), "wrong rank")
    labels = defaultdict(list)
    for i, u in enumerate(rows):
        for f in faces(u):
            labels[f].append(i)
    adj = {i: set() for i in range(len(rows))}
    for users in labels.values():
        need(len(users) <= 2, "multiplicity above two")
        if len(users) == 2:
            i, j = users
            adj[i].add(j)
            adj[j].add(i)
    odd = sum(1 for comp in components(adj) if len(comp) % 2
              and all(len(adj[x]) == k for x in comp))
    pairs = matching([sorted(adj[i]) for i in range(len(rows))])
    purchases = {rows[i] & rows[j] for i, j in pairs}
    paired = {x for e in pairs for x in e}
    purchases.update(rows[i]-{min(rows[i])} for i in range(len(rows)) if i not in paired)
    need(2*k*len(purchases) <= 2*len(labels) + k*odd, "shadow estimate")
    need(all(not purchases.isdisjoint(faces(t)) for t in rows), "uncovered member")
    return purchases, odd


def check_positions(family, groups):
    for g in groups:
        need(all(t in family for t in g), "absent offered member")
    for g, h in combinations(groups, 2):
        need(shadow(g).isdisjoint(shadow(h)), "contact across groups")


def pair_buy(ends):
    p, q = ends
    h = p & q
    v = min(h)
    return {h, p - {v}, (p ^ q) | {v}}


def alternative(family, cycles, singles=(), pairs=(), pair_faces=None):
    """All assumptions are checked, including the condition at paired contacts."""
    need(all(len(t) == 4 for t in family), "not four-sets")
    need(all(len(c) in (4, 6, 8) and valid(c) for c in cycles), "bad cycle")
    need(all(len(p & q) == 3 for p, q in pairs), "bad paired position")
    check_positions(family, list(cycles) + [(t,) for t in singles] + list(pairs))
    m = sum(len(c)//2 for c in cycles) + len(singles) + len(pairs)
    if pair_faces is None:
        pair_faces = set().union(*(pair_buy(v) for v in pairs))
    need(len(pair_faces) <= 3*len(pairs) and all(len(f) == 3 for f in pair_faces),
         "paired budget")
    need(all(not pair_faces.isdisjoint(faces(t)) for t in family
             if any(touch(t, p) and touch(t, q) for p, q in pairs)),
         "uncovered paired blocker")
    initial = shadow(singles) | pair_faces | set().union(*(paid(c) for c in cycles))
    pending = {t for t in family if initial.isdisjoint(faces(t))}
    for t in sorted(pending, key=key):
        def count(option):
            return sum(touch(t, u) for u in option)
        option = [min((c[::2], c[1::2]), key=count) for c in cycles]
        chosen = set(singles).union(*option)
        hits = [u for u in chosen if touch(t, u)]
        if not hits:
            chosen.update(next(u for u in pair if not touch(t, u)) for pair in pairs)
            chosen.add(t)
            need(len(chosen) == m+1, "wrong augmentation size")
            check_positions(family, [(u,) for u in chosen])
            return "packing", chosen
        if len(hits) == 1:
            need(all(not touch(t, u) for pair in pairs for u in pair),
                 "pending paired contact below two")
            u, = hits
            chosen.remove(u)
            updated = list(pairs) + [(t, u)]
            check_positions(family, [(v,) for v in chosen] + updated)
            need(len(chosen)+len(updated) == m, "wrong product size")
            return "product", (chosen, updated)
    extra, odd = shadow_cover(pending)
    free_count = sum(2*len(c) for c in cycles)
    need(len(shadow(pending)) + 4*odd <= free_count, "unpaid odd component")
    cover = initial | extra
    unused = free_count - len(shadow(pending))
    need(len(cover) + (unused+7)//8 <= 3*m+len(singles), "over budget")
    need(all(not cover.isdisjoint(faces(t)) for t in family), "incomplete cover")
    return "cover", cover


def two_packings(family, first, second, prepay=()):
    """Bound from two arbitrary equal-sized packings, subject to the residual tests."""
    m = len(first)
    need(m == len(second), "unequal sizes")
    need(all(len(t) == 4 for t in family), "not four-sets")
    for packing in (first, second):
        check_positions(family, [(t,) for t in packing])
    common = first & second
    h, s = len(common), m-len(common)
    a, b = shadow(first-common), shadow(second-common)
    e = len(a & b)
    free = a ^ b
    need(len(free) == 8*s-2*e, "wrong free count")
    prepay = set(prepay)
    need(prepay <= free, "wrong prepayments")
    initial = shadow(common) | (a & b) | prepay
    pending = {t for t in family if faces(t).isdisjoint(initial)}
    need(all(len(faces(t) & a) == len(faces(t) & b) == 2 for t in pending),
         "residual contacts are not balanced")
    extra, odd = shadow_cover(pending)
    absent = len(free - shadow(pending))
    numerator = 2*(e-2*s) + 4*len(prepay) + 2*odd - absent
    budget = 3*m + h + numerator//4
    cover = initial | extra
    need(len(cover) <= budget and all(not cover.isdisjoint(faces(t)) for t in family),
         "two-packing bound")
    return cover, budget

"""Find a cover, a larger packing, or a product with more paired positions."""
from itertools import combinations, product

from cover import adjacent, construct, faces, inspect, key, need, touches


def options(d):
    k, a, b = d
    a, b = sorted(a), sorted(b)
    return [tuple(k | {x, y} for x, y in zip(a, z)) for z in (b, b[::-1])]


def avoids(u, targets):
    return not any(touches(u, t) for t in targets)


def augment(singles, pairs, domains, targets, retained):
    result = set(singles) | set(targets) | set(retained.values())
    for i, d in enumerate(domains):
        if i not in retained:
            for opt in options(d):
                if all(avoids(u, targets) for u in opt):
                    result.update(opt)
                    break
            else:
                return None
    for pair in pairs:
        for u in pair:
            if avoids(u, targets):
                result.add(u)
                break
        else:
            return None
    return result


def exchange(singles, pairs, domains, requests, drop=None):
    """Each requested local will acquire its own paired position."""
    keep = set(singles)
    updated = []
    for index, pair in enumerate(pairs):
        if drop == index:
            keep.add(next(u for u in pair if all(not touches(u, t.target) for t in requests)))
        else:
            updated.append(pair)
    for i, d in enumerate(domains):
        for opt in options(d):
            if all(sum(touches(u, t.target) for u in opt) == int(i == t.i) for t in requests):
                keep.update(opt)
                break
        else:
            raise ValueError("unsatisfied exchange")
    for t in requests:
        u, = [v for v in keep if touches(v, t.target)]
        keep.remove(u)
        updated.append((u, t.target))
    return keep, updated


def alternative(family, singles, pairs, domains):
    """Input checks and verification of the returned witness are included."""
    m = len(singles) + len(pairs) + 2*len(domains)

    def packing(result):
        need(len(result) > m and result <= family, "wrong augmented size")
        need(all(not touches(u, v) for u, v in combinations(result, 2)), "not a packing")
        return "packing", result

    def improved(result):
        left, updated = result
        need(len(left) + len(updated) == m and len(updated) > len(pairs), "no increase")
        groups = [(u,) for u in left] + updated
        need(all(u != v and touches(u, v) for u, v in updated), "bad pair")
        need(all(u in family for g in groups for u in g), "absent new row")
        need(not any(touches(u, v) for a, b in combinations(groups, 2)
                     for u in a for v in b), "product contact")
        return "product", result

    _, end_of, owners, pending = inspect(family, singles, pairs, domains)
    locals_, doubles = [], []
    for t in sorted(pending, key=key):
        if not owners[t]:
            return packing(augment(singles, pairs, domains, [t], {}))
        if len(owners[t]) == 1:
            s, = owners[t]
            if not any(f in end_of for f in faces(t)):
                return improved(exchange(singles, pairs, domains, [s]))
            locals_.append(s)
        else:
            doubles.append(owners[t])
    requests = {}
    exposed = {(s.i, s.diagonal_label) for edge in doubles for s in edge}
    for t in locals_:
        if (t.i, t.diagonal_label) in exposed:
            pos = end_of[t.slot_label]
            other = requests.setdefault(pos, t)
            if other.slot_label != t.slot_label:
                return improved(exchange(singles, pairs, domains, [t, other], pos[0]))
    for s, t in combinations(locals_, 2):
        if adjacent(domains, s, t):
            keep = {s.i: domains[s.i][0] | {s.slot, t.slot}}
            got = augment(singles, pairs, domains, [s.target, t.target], keep)
            if got:
                return packing(got)
    for a, b in doubles:
        left = [s for s in locals_ if adjacent(domains, a, s)]
        right = [s for s in locals_ if adjacent(domains, b, s)]
        for s, t in product(left, right):
            keep = {a.i: domains[a.i][0] | {a.slot, s.slot},
                    b.i: domains[b.i][0] | {b.slot, t.slot}}
            got = augment(singles, pairs, domains, [a.target, s.target, t.target], keep)
            if got:
                return packing(got)
    return "cover", construct(family, singles, pairs, domains)[0]

"""Generate induced contact cycles by successive replacements."""
from collections import Counter
from itertools import combinations, product


def need(test, why):
    if not test:
        raise ValueError(why)


def row(*x):
    return frozenset(x)


def support(family):
    return set().union(*family)


def faces(t):
    return {t - {x} for x in t}


def shadow(family):
    return {f for u in family for f in faces(u)}


def touch(u, v):
    return len(u & v) >= 3


def word(t):
    return "".join(str(x) for x in sorted(t))


def points(c):
    return tuple(sorted(sum(1 << i for i, u in enumerate(c) if x in u)
                        for x in support(c)))


def canonical(masks, n):
    def image(a, step):
        return tuple(sorted(sum(((s >> ((a + step*i) % n)) & 1) << i
                                for i in range(n)) for s in masks))
    return min(image(a, step) for a in range(n) for step in (1, -1))


def cycles(n):
    """Retain the row numbering. Use only one new point at each extension."""
    found = set()

    def extend(c):
        last = c[-1]
        pool = support(c)
        pool.add(max(pool) + 1)
        for x, y in product(sorted(last), sorted(pool - last)):
            u = (last - {x}) | {y}
            if any(touch(u, w) for w in c[1:-1]):
                continue
            if len(c) + 1 < n:
                if touch(c[0], u) or len(c[0] - u) > n - len(c):
                    continue
                yield from extend(c + (u,))
            elif len(u & c[0]) == 3:
                cycle = c + (u,)
                key = points(cycle)
                if key not in found:
                    found.add(key)
                    yield cycle

    yield from extend((row(0, 1, 2, 3), row(1, 2, 3, 4), row(2, 3, 4, 5)))


def valid(c):
    return (len(set(c)) == len(c) and all(len(u) == 4 for u in c) and
            all(touch(c[i], c[j]) == (j-i in (1, len(c)-1))
                for i, j in combinations(range(len(c)), 2)))


def paid(c):
    return {u & c[i-1] for i, u in enumerate(c)}


def candidates(c):
    active = paid(c)
    for v in combinations(sorted(support(c)), 4):
        t = row(*v)
        if not active.isdisjoint(faces(t)):
            continue
        a, b = [{u & t for u in c[j::2] if touch(u, t)} for j in (0, 1)]
        if len(a) == len(b) and len(a) in (1, 2):
            yield t, a | b


def components(adj):
    todo = set(adj)
    while todo:
        t = todo.pop()
        seen = {t}
        stack = [t]
        while stack:
            x = stack.pop()
            new = adj[x] - seen
            stack.extend(new)
            seen.update(new)
            todo.difference_update(new)
        yield seen


def check_cycle(c):
    n = len(c)
    need(valid(c), "bad cycle")
    data = dict(candidates(c))
    free = shadow(c) - paid(c)
    need(len(free) == 2*n, "wrong free labels")
    used = Counter(f for labels in data.values() for f in labels)
    need(set(used) <= free, "wrong labels used")
    need(max(used.values(), default=0) <= 2, "multiplicity above two")
    for labels in data.values():
        if len(labels) == 4:
            need(any(used[f] == 1 for f in labels), "closed internal candidate")
    singles = {t for t, labels in data.items() if len(labels) == 2}
    adj = {t: {u for u in singles-{t} if data[t] & data[u]} for t in singles}
    need(all(len(ns) <= 2 for ns in adj.values()), "high local degree")
    loops = [s for s in components(adj) if all(len(adj[u]) == 2 for u in s)]
    sizes = tuple(sorted(map(len, loops)))
    need(all(k == n or (n == 8 and k == 4) for k in sizes), "wrong loop length")
    case = "-"
    if n == 6 and loops:
        unused = 2*n - len(used)
        spare = {t: faces(t)-data[t] for t in singles}
        if len(loops) == 1 and unused >= 4:
            case = "A"
        elif len(loops) == 1:
            freq = Counter(f for t in loops[0] for f in spare[t])
            need(max(freq.values()) >= 3, "missing common spare triple")
            case = "B"
        else:
            need(len(loops) == 2 and len(data) == 12, "wrong two-loop type")
            a, b = loops
            for x, y in ((a, b), (b, a)):
                partners = [{v for v in y if spare[t] & spare[v]} for t in x]
                need(all(len(group) == 1 for group in partners), "wrong partners")
            case = "C"
    return len(singles), len(data)-len(singles), 2*n-len(used), sizes, case

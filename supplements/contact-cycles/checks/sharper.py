"""Find the cover with the improved numerical bound by a polynomial search."""
from itertools import combinations
from circuits import components, faces, need, row, shadow, touch
from cover import check_positions, key
from pairing import matching

def extension(residual, witnesses, mu):
    if 2*mu + len(witnesses) > len(residual):
        return None
    vertices = sorted(residual, key=key) + sorted(witnesses, key=key)
    n = len(vertices)
    graph = [[] for _ in vertices]
    for i, t in enumerate(vertices[:len(residual)]):
        for j in range(i+1, n):
            if touch(t, vertices[j]):
                graph[i].append(j)
                graph[j].append(i)
    pairs = matching(graph)
    if len(pairs) != mu + len(witnesses):
        return None
    matched = {i for edge in pairs for i in edge}
    need(all(i in matched for i in range(len(residual), n)), "unmatched witness")
    result = {vertices[i] & vertices[j] for i, j in pairs}
    result.update(t - {min(t)} for i, t in enumerate(vertices) if i not in matched)
    need(len(result) <= len(residual)-mu, "residual cost exceeded")
    return result

def short_bound(family, first, second):
    m = len(first)
    need(m == len(second) and m > 0, "unequal or empty packings")
    need(all(len(t) == 4 for t in family), "not four-sets")
    for group in (first, second):
        check_positions(family, [(t,) for t in group])
    diff = first ^ second
    common = first & second
    h = len(common)
    adj = {v: {u for u in diff-{v} if touch(v, u)} for v in diff}
    need(all(len(q) == 2 for q in adj.values()), "not a union of cycles")
    cycles = list(components(adj))
    need(all(len(c) in (4, 6, 8) for c in cycles), "long cycle")
    for t in family - (first | second):
        def count(items):
            return sum(touch(t, u) for u in items)
        need(count(common) + sum(min(count(c & first), count(c & second))
                                  for c in cycles) >= 2, "fewer than two contacts")
    initial = shadow(first) & shadow(second)
    residual = {t for t in family if faces(t).isdisjoint(initial)}
    rho = len((shadow(first) ^ shadow(second)) - shadow(residual))
    saving = (1 if h == 0 else 2 if h <= 2 else 3)
    target = 3*m+h-max(saving, (rho+7)//8)
    if m == h == 1:
        need(family == first, "unexpected singleton family")
        return {min(initial, key=key)}, target
    vertices = sorted(residual, key=key)
    graph = [[j for j, u in enumerate(vertices) if t != u and touch(t, u)]
             for t in vertices]
    mu = len(matching(graph))
    count = max(0, len(initial)+len(residual)-mu-target)
    need(count <= 3, "too many requested deletions")
    for removed in combinations(sorted(initial, key=key), count):
        if any(len(x & y) >= 2 for x, y in combinations(removed, 2)):
            continue
        base = initial - set(removed)
        witnesses = {t for t in family-residual if faces(t).isdisjoint(base)}
        extra = extension(residual, witnesses, mu)
        if extra is None:
            continue
        cover = base | extra
        need(len(cover) <= target, "new bound missed")
        need(all(not faces(t).isdisjoint(cover) for t in family), "uncovered member")
        return cover, target
    raise ValueError("no deletion passed")

def examples():
    # The complete family has six cycle contacts, all with witnesses.
    support = frozenset(range(6))
    complete = {frozenset(r) for r in combinations(support, 4)}
    first = {support-{i, (i+1) % 6} for i in (0, 2, 4)}
    second = {support-{i, (i+1) % 6} for i in (1, 3, 5)}
    initial = shadow(first) & shadow(second)
    need(len(initial) == 6 and all(any(faces(t) & initial == {f} for t in complete)
                                   for f in initial), "missing initial witness")
    sizes = []
    for h in (0, 1, 2, 3, 6):
        common = {frozenset(range(6+4*i, 10+4*i)) for i in range(h)}
        cover, limit = short_bound(complete | common, first | common, second | common)
        sizes.append((len(cover), limit))
    isolated = {row(4, 5, 6, 7)}
    need(len(short_bound(isolated, isolated, isolated)[0]) == 1, "singleton")
    try:
        short_bound(complete | {row(0, 1, 2, 6)}, first, second)
    except ValueError as exc:
        need(str(exc) == "fewer than two contacts", "wrong reason for rejection")
    else:
        raise ValueError("bad local certificate accepted")
    print("New cover on all four-sets of six points plus common members", sizes)
    print("Singleton covered and failed local certificate rejected")

if __name__ == "__main__":
    examples()

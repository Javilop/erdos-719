"""The connected example and a direct test of the odd-cycle purchase."""
from itertools import combinations, product
from cover import row, touches, need, faces, construct, domain_rows
from examples import blocks, score, connected


def name(i, c):
    return c+str(i % 5)


def ring():
    base, offers, central = {}, {}, []
    switches = {}
    family = set()
    for i in range(5):
        d = row(name(i, "a"), name(i, "b"))
        left, right = name(i-1, "z"), name(i, "z")
        u = d | {left, right}
        central.append(u)
        a, b = [tuple(name(k, j) for k in (i-1, i+1)) for j in "ab"]
        p, q = d | set(a), d | set(b)
        group = {u, p, q}
        for v in group:
            base[v] = d
            offers[v] = set()
        for v, w, changes in (
            (u, p, (d | {left, a[0]}, d | {right, a[1]})),
            (u, q, (d | {left, b[0]}, d | {right, b[1]})),
            (p, q, (d | {a[0], b[1]}, d | {b[0], a[1]}))
        ):
            offers[v].add(w)
            offers[w].add(v)
            switches[v, w] = switches[w, v] = changes
            group.update(changes)
        need(len(group) == 9 and score(group) == (3, 0), "nine-row block")
        family.update(group)
    return family, base, central, offers, switches


def check():
    family, base, central, offers, switches = ring()
    packed = set(base)
    need(len(packed) == 15 and len(family) == 45, "size of the ring")
    need(all(not touches(u, v) for u, v in combinations(packed, 2)), "initial contact")
    need(connected(family), "ring disconnected")
    for u in packed:
        need(len(offers[u]) == 2, "short list")
        for w in offers[u]:
            d = base[u]
            need(d == u & w == base[w], "wrong common base")
            x, y = switches[u, w]
            need(x & y == d and x | y == u | w, "invalid switch")
            for t in (x, y):
                need({v for v in packed if touches(t, v)} == {u, w}, "extra owner")
    # For partners in the ring a direct change suffices. For all other
    # pairs test the existence of compatible choices on their two lists.
    blocked = set()
    for u, v in combinations(packed, 2):
        if v in offers[u]:
            continue
        if not any(w != k and all(not touches(x, y)
                     for x, y in product(switches[u, w], switches[v, k]))
                   for w, k in product(offers[u], offers[v])):
            blocked.add(row(u, v))
    need(blocked == {row(central[i-1], central[i]) for i in range(5)}, "wrong cycle")
    # In the ring the initial payment at the base of each marked row
    # already covers every row. Each change uses a rim point from each owner.
    bought = {v - {t} for v, d in base.items() for t in v-d}
    need(len(bought) == 30, "purchase count")
    need(all(bought.intersection(faces(v)) for v in family), "missed row in ring")
    old, pairs, squares = blocks()
    used = set().union(*(domain_rows(d) for d in squares), *map(set, pairs))
    need({v for v in old if row("a", "c", "d") <= v} ==
         {frozenset("qacd")}, "wrong interface")
    need(not any(row("a", "c", "d") <= v for v in used), "occupied interface")
    cover, budget, _ = construct(old, set(), pairs, squares)
    merged = set(family)
    for k in (0, 2):
        table = {"a": name(k, "a"), "c": name(k-1, "z"), "d": name(k, "z")}
        def convert(t):
            return frozenset(table.get(i, "copy"+str(k)+"_"+i) for i in t)
        addition = {convert(t) for t in old}
        need(set().union(*addition) & set().union(*merged) == set(table.values()),
             "extra shared point")
        need(not any(touches(convert(t), x) for t in used for x in family),
             "contact with an offered row")
        merged.update(addition)
        bought.update(map(convert, cover))
    need(len(merged) == 129 and connected(merged), "combined family")
    need(all(bought.intersection(faces(v)) for v in merged), "missed row")
    need(len(bought) == 92 and budget == 33, "combined cost")
    print("Odd cycle, central rows, blocked pairs, marked singles",
          len(central), len(blocked), len(packed))
    print("Combined example", len(merged), "rows, optimum (37, 6),",
          len(bought), "explicit purchases, bound 111")


if __name__ == "__main__":
    check()

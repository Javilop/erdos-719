"""Incidences of two full menus at a pair of owners.  No lost choices."""
from collections import Counter
from itertools import combinations, product

from upgrades import move, need, private, row, tip_words, touches


def profiles():
    t = row(0, 1, 2, 3)
    u = [move(t, i, 4 + i) for i in range(2)]
    count = Counter()
    held_pairs = [list(combinations(t - row(i), 2)) +
                  [(v, v) for v in sorted(t - row(i))] for i in (0, 1)]
    words = {size: list(tip_words(size)) for size in product((3, 4), repeat=2)}
    for held in product(*held_pairs):
        lengths = tuple(3 if h != v else 4 for h, v in held)
        for tips in words[lengths]:
            count["inputs"] += 1
            moves, partners = {}, {}
            for i, c in product(range(2), repeat=2):
                h, v = held[i][c], held[i][1 - c]
                base = row(4 + i, h)
                if h == v:
                    s, r = sorted(u[i] - base)
                    y, z = tips[i][2 * c:2 * c + 2]
                else:
                    s = v
                    r, = u[i] - base - row(s)
                    y, z = tips[i][0], tips[i][1 + c]
                partners[i, c] = base | row(y, z)
                moves[i, c, 0] = move(u[i], s, y)
                moves[i, c, 1] = move(u[i], r, z)
            if not private(u, partners, moves):
                continue
            count["legal"] += 1
            bad = set()
            for c, d in product(range(2), repeat=2):
                share = partners[0, c] == partners[1, d]
                cross = [(s, r) for s, r in product(range(2), repeat=2)
                         if touches(moves[0, c, s], moves[1, d, r])]
                if share:
                    need(len(cross) == 2, "wrong shared-partner pattern")
                else:
                    need(len(cross) <= 1, "too many move contacts")
                    for s, r in cross:
                        same = u[0] - moves[0, c, s] == u[1] - moves[1, d, r]
                        if same:
                            need((held[0][c], held[1][d]) == (1, 0),
                                 "wrong held points in a reciprocal contact")
                if share or cross:
                    bad.add((c, d))
            need(len(bad) == len({c for c, _ in bad}) == len({d for _, d in bad}),
                 "incompatibilities do not form a matching")
            if len(bad) == 2:
                count["perfect"] += 1
                need(1 not in held[0] and 0 not in held[1],
                     "perfect matching with a held hole")
    need(count["perfect"] > 0, "perfect cases missing")
    print("Full menus", dict(sorted(count.items())))


if __name__ == "__main__":
    profiles()

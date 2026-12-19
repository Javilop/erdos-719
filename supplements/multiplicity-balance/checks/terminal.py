"""Vetoes in the terminal family. Javi Lopez with OpenAI Codex."""
from itertools import combinations, combinations_with_replacement, product
from local import need


def lists(d):
    # Sort lists, and replace a veto outside their intersection by no veto.
    # This preserves both feasibility and all counts in Sections 8 and 9.
    pairs = list(combinations(range(d), 2))
    colors = (1, 2, 4)
    words = list(product(colors, repeat=d))
    hit = [[sum(1 << t for t, w in enumerate(words) if w[i] & a)
            for a in range(8)] for i in range(d)]
    bans = [[hit[i][c] & hit[j][c] for c in range(8)] for i, j in pairs]
    checked = failed = 0
    sharp = set()
    for data in combinations_with_replacement(range(int(d < 4), 8), d):
        allowed = (1 << len(words)) - 1
        for i, mask in enumerate(data):
            allowed &= hit[i][mask]
        lengths = [m.bit_count() for m in data]
        options = [[0] + [c for c in colors if c & data[i] & data[j]]
                   for i, j in pairs]
        for veto in product(*options):
            checked += 1
            keep = allowed
            for z, c in zip(bans, veto):
                keep &= ~z[c]
            if keep:
                continue
            failed += 1
            deg = [0] * d
            for (i, j), c in zip(pairs, veto):
                if c:
                    deg[i] += 1
                    deg[j] += 1
            if d < 4:
                directed = sum(v for v, l in zip(deg, lengths) if l == 1)
                need(directed >= 2)
                if directed == 2:
                    sharp.add("two directed vetoes")
            else:
                a, b, c = (lengths.count(i) for i in (2, 1, 0))
                k = sum(v < 3 and l == 2 for v, l in zip(deg, lengths))
                excess = a + 3*b + 4*c - 4
                need(excess >= 0 and (excess > 0 or k == 0))
                need(7*excess >= 4*k + b - a)
                if 6*excess < 4*k + b - a:
                    sharp.add("coefficient six rejected")
                if excess == 0 and c == 0:
                    sharp.add("zero excess with no empty list")
    print("positions, systems, failures to choose:", d, checked, failed)
    return sharp


if __name__ == "__main__":
    found = set().union(*(lists(d) for d in range(1, 5)))
    need(found == {"two directed vetoes", "coefficient six rejected",
                   "zero excess with no empty list"})
    print(", ".join(sorted(found)))

"""Maximum graph matching by augmenting paths and odd-cycle contraction."""
from collections import deque
from functools import lru_cache
from itertools import combinations

from circuits import need


def matching(adj):
    """Undirected graph on 0,...,n-1 as symmetric lists of neighbours."""
    n = len(adj)
    mate = [-1] * n

    def search(root):
        queue = deque([root])
        outer = {root}
        pred = [-1] * n
        base = list(range(n))

        def ancestors(v):
            while True:
                v = base[v]
                yield v
                if mate[v] == -1:
                    return
                v = pred[mate[v]]

        def contract(x, y):
            branch = set(ancestors(x))
            common = next(b for b in ancestors(y) if b in branch)
            merged = set()
            for v, prev in ((x, y), (y, x)):
                while base[v] != common:
                    w = mate[v]
                    merged.update((base[v], base[w]))
                    pred[v] = prev
                    prev, v = w, pred[w]
            for i, b in enumerate(base):
                if b in merged:
                    base[i] = common
                    if i not in outer:
                        outer.add(i)
                        queue.append(i)

        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if base[u] == base[v] or mate[u] == v:
                    continue
                if v in outer:
                    contract(u, v)
                elif pred[v] < 0:
                    pred[v] = u
                    if mate[v] < 0:
                        while v >= 0:
                            a = pred[v]
                            nxt = mate[a]
                            mate[a], mate[v] = v, a
                            v = nxt
                        return
                    outer.add(mate[v])
                    queue.append(mate[v])

    for v in range(n):
        if mate[v] < 0:
            search(v)
    need(all(u == -1 or (u in adj[v] and mate[u] == v) for v, u in enumerate(mate)),
         "invalid matching")
    return [(v, u) for v, u in enumerate(mate) if u > v]


def small(n=6):
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [[] for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if mask & (1 << i):
                adj[x].append(y)
                adj[y].append(x)

        @lru_cache(None)
        def optimum(free):
            if not free:
                return 0
            x = min(free)
            rest = free-{x}
            return max([optimum(rest)] + [1+optimum(rest-{y}) for y in adj[x] if y in rest])

        need(len(matching(adj)) == optimum(frozenset(range(n))), "wrong matching size")
    print("Matching sizes checked on", 1 << len(edges), "graphs on", n, "vertices")


if __name__ == "__main__":
    small()

"""Supplementary checks of repeated colors and the joint purchase."""
from itertools import combinations as choose, permutations

def require(test, name):
    if not test:
        raise ArithmeticError(name)

def touch(x, y):
    return len(x & y) >= 3

def share(x, y):
    for a in x-y:
        for b in y-x:
            yield x & y | {a, b}

def run():
    H = frozenset("012")
    d, e, t = "345"
    i = H | {d}
    cases = 0
    for b, c in permutations(H, 2):
        a, = H - {b, c}
        for u, v in permutations("67", 2):
            J = H-{b} | {u}
            K = H-{c} | {v}
            j = J | {t}
            k = K | {t}
            Pj = J | {e}
            require(not any(touch(x, y) for x, y in choose((i, j, k), 2)), "packing")
            dist = {x for x in share(i, j) if not touch(x, Pj) and not touch(x, k)}
            require(dist == {i-{b} | {t}}, "forced double")
            # A different-direction A neighbor at j is prescribed by Mixed III.
            A = frozenset((d, e, t, u))
            B = frozenset((d, e, t, v))
            require(touch(A, B), "two nonrepeated mixed neighbors")
            cover = (frozenset((a, d, e)), frozenset((a, t, e)),
                     frozenset((a, d, t)), i-{a}, j-{a}, k-{a})
            required = []
            for U, base, color in ((i,H,t),(j,J,d),(k,K,d)):
                for x in base:
                    required += [U-{x} | {e}, U-{x} | {color}]
            for row in required:
                require(any(face < row for face in cover), "unpaid row")
            require(all(any(face < row and sum(g < row for g in cover)==1
                            for row in required) for face in cover), "deletion control")
            cases += 1
    print("Joint purchase", cases, "ordered stars, 18 rows checked per star")


if __name__ == "__main__":
    run()

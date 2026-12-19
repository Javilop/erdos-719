"""Exact upper sums by trapezoids. Python 3.10+ and the standard library."""
from fractions import Fraction as Q
from math import ceil, comb
from pathlib import Path

TARGET = Q(101, 100)
SCALE = 10**15
LEVELS = 55
STEPS = 6


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def root(x, degree):
    # The upper and lower integer powers check the rate we actually use.
    a = (x.numerator * SCALE**degree) // x.denominator
    y = 1 << ((a.bit_length() + degree - 1) // degree)
    while y**degree > a:
        y = ((degree - 1) * y + a // y**(degree-1)) // degree
    require(0 < y <= SCALE and y**degree <= a < (y + 1)**degree, "rate")
    return Q(y, SCALE)


def validate(rows):
    end = 40
    last_A, last_d = Q(1, 92), 3
    for K, U, degree, num, den, price, p in rows:
        require(end + 1 == K <= U and degree >= last_d, "endpoints")
        require(min(num, den, price, p) > 0, "positive parameters")
        A = Q(num, den)
        require(A * K**(degree-last_d) >= last_A, "transition")
        end, last_d, last_A = U, degree, A
    require(len(rows) == 43 and end == 16383, "ranges")
    require(last_d == 5 and last_A <= Q(7, 4000), "tail transition")


def arithmetic(row):
    K, U, degree, num, den, price, p = row
    P = Q(price, 100*K)
    h = P * (p+1)**2 / (2*p+1)
    require(0 < h <= Q(1, 2) and K//2 >= 12, "cutoff")
    w, cap, fraction = {}, {}, {}
    for j in range(2, 6):
        w[j] = h**j / comb(p+j, j)
        w[j] += (j * h**(2*j - 1) /
                 (2 * (2*j - 1) * (1 - h**(j-1)) * comb(p+2*j-1, 2*j-1)))
        endpoint = U if degree >= j else K
        cap[j] = Q(num, den) * K**j * w[j] * Q(endpoint)**(degree-j)
        fraction[j] = Q(K, U)**(j-2) * h**j / (comb(p+j, j)*w[2])
        require(0 < fraction[j] <= 1, "tail correction")
    require(all(w[i] > w[i+1] for i in range(2, 5)), "weight order")
    return P, h, w, cap, fraction


def certificate(row):
    K = row[0]
    P, h, w, cap, fraction = arithmetic(row)
    gross = (K-1-TARGET)*P - h**12
    # Round up on the initial interval and on each subsequent interval.
    total = ceil(cap[2] * SCALE / 2**LEVELS)
    used = [0] * 5
    right = Q(1, 2**LEVELS)
    for j in range(LEVELS, 0, -1):
        for i in range(STEPS):
            a = Q(STEPS+i, STEPS * 2**j)
            b = Q(STEPS+i+1, STEPS * 2**j)
            require(right == a < b, "partition")
            right = b
            y = (1/a + 1/b) / 2
            # One branch and one rate apply to the entire interval.
            options = [(cap[2], 1)]
            for t in (2, 3, 4):
                c = K-2 if t == 2 else K
                s = root((t-1) * (2 if t == 2 else 1) * w[t] / (c*y), t)
                H = max((2 if l == 2 else 1)*w[l]/s**(l-1)
                        for l in range(2, t+1))
                F = H + t*c*w[2]
                if t > 2:
                    F += t*(t-1)*w[3]/s
                mixed = F + y*(t*P + c*s)
                options.append((cap[t+1] + (1 - fraction[t+1])*mixed, t))
            v, t = min(options)
            used[t] += 1
            total += ceil((b-a) * v * SCALE)
    require(right == 1, "incomplete partition")
    return gross - Q(total, SCALE) - TARGET, total, used[1:]

def tail():
    K = 2**14
    c, b, A = Q(4), Q(5, 16), Q(7, 4000)
    weights = {j: c**j / ((j+1)*(1-(c/K)**(j-1))) for j in range(2, 6)}
    H = max((2 if j == 2 else 1)*weights[j]/b**(j-1) for j in (2, 3, 4))
    a = Q(7, 10)
    require(1 + a + a*a/2 + a**3/6 > 2, "log bound")
    terms = [A*weights[2]/K, A*weights[5], 4*(H/K + b),
             16*weights[3]/(b*K**2), 4*weights[2]/K, 48*14*a/K]
    net = 3*(1-(1+TARGET)/K) - (c/K)**6 - sum(terms)
    require(net > Q(10113, 10000), "tail price")
    require(net - Q(1, 20000)*(weights[5] + weights[2]/K) < TARGET,
            "negative control for the same bound at A = 9/5000")
    print("Tail gain in trillionths rounded down", (net * 10**12)//1)


def run():
    rows = [tuple(map(int, line.split())) for line in
            Path(__file__).with_name("ranges.txt").read_text(encoding="ascii").splitlines()]
    validate(rows)
    bad = [rows[1:], rows[:-1], [rows[0], rows[0], *rows[2:]],
           [*rows[:2], (*rows[2][:3], 1, 93, *rows[2][5:]), *rows[3:]]]
    for altered in bad:
        try:
            validate(altered)
        except ArithmeticError:
            continue
        raise ArithmeticError("accepted a damaged table")

    small = []
    for k in range(4, 41):
        a = k-2
        B = 2*k+(a-2)*(k-1-TARGET) - comb(a+1, 2)*TARGET
        small.append((B - Q(k**3, 92), k))
    require(min(small) == (Q(8229, 2300), 40), "small ranks")
    print("Graph excess, minimum and rank", *min(small))
    print("K U Cost_rounded_up_1e-15 Excess_rounded_down_1e-6 Direct t2 t3 t4")
    margins = []
    for row in rows:
        gain, units, counts = certificate(row)
        margins.append((gain, row[0]))
        require(gain > Q(48, 10000), "price margin")
        print(*row[:2], units, (gain * 10**6)//1, *counts)
    gap, rank = min(margins)
    print("Cells checked", len(rows) * LEVELS * STEPS)
    print("Least excess in trillionths rounded down", (gap*10**12)//1, "at", rank)
    tail()
    print("Four damaged tables rejected")


if __name__ == "__main__":
    run()

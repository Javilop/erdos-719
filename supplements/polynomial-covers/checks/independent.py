"""Independent rational certificate for the table in ranges.txt.

The only inputs are the seven integer parameters on each line. Integration
uses an upper bound from the positive series for the inverse hyperbolic
tangent, on intervals whose largest endpoint ratio is 7/6. The code uses
the Python standard library. Run with Python 3.10 or later.
"""

from collections import Counter
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path


TARGET = Q(101, 100)
SCALE = 2**96


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def lower_decimal(x, places=10):
    unit = 10**places
    p = int(x * unit // 1)
    sign = "-" if p < 0 else ""
    return sign + str(abs(p) // unit) + "." + str(abs(p) % unit).zfill(places)


def upper_decimal(x, places=10):
    return lower_decimal(x + Q(1, 10**places), places)


def read_ranges():
    path = Path(__file__).with_name("ranges.txt")
    lines = path.read_text(encoding="ascii").splitlines()
    rows = [tuple(map(int, line.split())) for line in lines if line.strip()]
    check(len(rows) == 43, "expected 43 ranges")
    next_rank = 41
    previous_degree, previous_multiplier = 3, Q(1, 92)
    for K, U, degree, num, den, price, p in rows:
        check(next_rank == K <= U, "gap or overlap")
        check(3 <= degree <= 5, "invalid degree")
        check(min(num, den, price, p) >= 1, "invalid parameter")
        check(degree >= previous_degree, "power decreases")
        check(Q(num, den) * K**(degree-previous_degree) >= previous_multiplier,
              "coefficient decreases at the change of range")
        previous_degree, previous_multiplier = degree, Q(num, den)
        next_rank = U + 1
    check(next_rank == 16384, "incorrect last rank")
    check(previous_degree <= 5, "final power")
    check(Q(7, 4000) * next_rank**(5-previous_degree) >= previous_multiplier,
          "last coefficient comparison")
    return rows


def price_grid():
    # The first piece ends at 3^(-40). Split the remainder into 40 blocks
    # of endpoint ratio 3 and divide each block into 12 equal cells.
    end = Q(1, 3**40)
    grid = []
    for j in range(1, 41):
        width = Q(1, 6 * 3**j)
        for i in range(6, 18):
            # The integral of 1/v on this cell is 2*atanh(1/(2i+1)).
            y = Q(1, 2 * i + 1)
            log_bound = 2 * (y + y**3 / 3 + y**5 / (5 * (1 - y*y)))
            check(Q(1, i + 1) < log_bound < Q(1, i), "log bracket")
            grid.append((width, log_bound / width))
    check(sum(width for width, _ in grid) + end == 1, "partition")
    return end, grid


def sampling_rate(x, degree):
    # Return the next strictly larger dyadic number at resolution 2^(-96).
    # If necessary truncate at one. Only the resulting rational rate enters
    # the price test, so no claim of optimality is required.
    check(2 <= degree <= 4 and x > 0, "root input")
    value = x.numerator * SCALE**degree // x.denominator
    check(value > 0, "root resolution")
    if degree == 2:
        n = isqrt(value)
    elif degree == 4:
        n = isqrt(isqrt(value))
    else:
        n = 1 << ((value.bit_length() + 2) // 3)
        while True:
            new = (2 * n + value // n**2) // 3
            if new >= n:
                break
            n = new
    check(n**degree <= value < (n + 1)**degree, "integer root")
    return min(Q(1), Q(n + 1, SCALE))


def integral(h, p, k):
    # Integral from 0 to h of (1-u/h)^p u^k.
    return h**(k+1) * Q(factorial(k) * factorial(p), factorial(k+p+1))


def coefficients(row):
    K, U, degree, num, den, price, p = row
    P = Q(price, 100 * K)
    h = P * (p + 1)**2 / (2 * p + 1)
    check(0 < h <= Q(1, 2) and K // 2 >= 12, "invalid priority cutoff")
    check(h * (Q(1, p + 1) + Q(p, (p + 1)**2)) == P, "priority income")
    w = {}
    mass = {}
    discount = {}
    for j in range(2, 6):
        leading = j * integral(h, p, j - 1)
        error = j * integral(h, p, 2*j - 2) / (2 * (1 - h**(j-1)))
        w[j] = leading + error
        # k^j w_j(k) decreases with k. For the upper tail bound maximize
        # k^(degree-j) at one of the two ends of the interval.
        mass[j] = Q(num, den) * K**degree * w[j] * max(1, Q(U, K)**(degree-j))
        # Uniform lower bound on w_j(k) / w_2(k).
        discount[j] = Q(K, U)**(j-2) * leading / w[2]
        check(0 < discount[j] < 1, "discount")
    check(all(w[j] > w[j+1] for j in range(2, 5)), "weight order")
    gross = (K - 1 - TARGET) * P - h**12
    return K, P, w, mass, discount, gross


def sampled_bound(K, P, w, L, t, s):
    # Rate s is the value at K. At rank k, multiply by (K-2)/(k-2)
    # for t=2 and by K/k otherwise.
    check(0 < s <= 1, "sample rate")
    H = max((1 + (j == 2)) * w[j] / s**(j-1) for j in range(2, t+1))
    faces = K - 2 if t == 2 else K
    # The following terms group interactions by the number of shared owners.
    disjoint = faces * s * L
    one = t * P * L + t * faces * w[2]
    two = 0 if t == 2 else max(4, t * (t - 1)) * w[3] / s
    return H + disjoint + one + two


def certificate(row, partition):
    K, P, w, mass, discount, gross = coefficients(row)
    start, grid = partition
    usage = Counter()
    direct = start * mass[2]
    half_rate = direct
    double_size = 2 * direct
    no_discount = direct
    for width, L in grid:
        # Keep each candidate branch fixed throughout this cell.
        options = [(mass[2], 1, None, Q(0))]
        for t in (2, 3, 4):
            factor = K - 2 if t == 2 else K
            trial = (t-1) * (1 + (t == 2)) * w[t] / (factor * L)
            s = sampling_rate(trial, t)
            bound = sampled_bound(K, P, w, L, t, s)
            price = mass[t+1] + (1 - discount[t+1]) * bound
            options.append((price, t, s, bound))
        best, t, s, bound = min(options)
        usage[t] += 1
        direct += width * best
        # Sensitivity checks with the chosen branches fixed.
        double_size += width * (best + mass[t+1])
        no_discount += width * (mass[t+1] + bound)
        if t == 1:
            half_rate += width * mass[2]
        else:
            revised = sampled_bound(K, P, w, L, t, s / 2)
            half_rate += width * (mass[t+1] + (1 - discount[t+1]) * revised)
    return gross, direct, half_rate, double_size, no_discount, usage


def graph_range():
    margins = []
    for k in range(4, 41):
        a = k - 2
        bound = 2*k + (a-2)*(k-1-TARGET) - TARGET*a*(a+1)/2
        margins.append((bound - Q(k**3, 92), k))
    check(min(margins)[0] > 0, "small ranks")
    print("Graph range 4 through 40. Least excess and rank", *min(margins))


def run():
    graph_range()
    grid = price_grid()
    worst = []
    used = Counter()
    failures = Counter()
    print("K U Upper_cost Lower_saving Cells_direct Cells_2 Cells_3 Cells_4")
    for row in read_ranges():
        K, U = row[:2]
        gross, cost, half, twice, plain, usage = certificate(row, grid)
        gain = gross - cost
        check(gain > TARGET, "insufficient saving at " + str(K))
        worst.append((gain - TARGET, K, U))
        print(K, U, upper_decimal(cost), lower_decimal(gain),
              *(usage[j] for j in range(1, 5)), flush=True)
        used.update(usage)
        for name, trial in (("half rate", half), ("twice the size", twice),
                            ("no tail discount", plain)):
            failures[name] += int(gross - trial < TARGET)
    gap, K, U = min(worst)
    print("Cells checked", sum(used.values()))
    check(gap > Q(6, 1000), "minimum margin")
    print("Least margin above 1.01 exceeds", lower_decimal(gap, 12),
          "on interval", f"[{K}, {U}]")
    for name in sorted(failures):
        print("Ranges failing the fixed policy with", name, failures[name])
    check(failures["half rate"] == failures["twice the size"] == 43,
          "negative controls did not detect a change")


if __name__ == "__main__":
    run()

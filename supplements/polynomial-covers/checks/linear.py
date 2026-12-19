"""Rational check of the linear saving for polynomial size ratios.

The proof bounds real logarithms and roots by inequalities on the integer
n = floor(log_2 k). All computations in this file are exact.
"""

from fractions import Fraction as Q


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def upper(x, places=14):
    unit = 10**places
    u = -((-x.numerator * unit) // x.denominator)
    return str(u // unit) + "." + str(u % unit).zfill(places)


def uniform_tail(c, degree, base_power, root, n0, goal):
    # For integers n >= n0 test
    #       c * n^degree * 2^(-base_power*n/root) < goal.
    # After taking the indicated integer power, consecutive terms have
    # decreasing ratio. The first term and first ratio therefore suffice.
    r = Q(n0 + 1, n0) ** (degree * root) / 2**base_power
    check(r < 1, "tail monotonicity")
    first = (c * n0**degree)**root / 2**(base_power * n0)
    check(first < goal**root, "tail endpoint")


def powers(bits):
    # Consecutive terms two indices apart increase by a factor at most
    # 2 from t and by factors 2^(3*2-bits) or 2^(6*2-bits)
    # from the powers of two.
    h = Q(1, 2**bits)
    rho = max(2 * 2**6 * h, 2 * 2**12 * h)
    check(rho < 1, "ratio for powers of h")
    first = 0
    for t in (2, 3):
        A = 2**(3*t)
        r = t // 2
        first += 8*t*A*h**r + 4*t*A*A*h**(r+1)
    return first / (1 - rho)


def filters():
    # The first two probabilities are bounded by the conditional means
    # divided by 1 and by R, respectively. Triangle witnesses are ordered.
    # The common-face term is R^2/(16 k) with R^2/k < 1/4.
    terms = [Q(1, 8), Q(1, 4), Q(1, 16*4), Q(1, 4*16)]
    survival = 1 - sum(terms)
    check(survival == Q(19, 32), "deletion estimate")
    # For j below 2t, the probability of choosing the centre of a star
    # is >= 1/(1+2^(2t-1)). Check R/(1+2^(2t-1)) >= t
    # at t=2. The numerator multiplier grows by 8 on each step,
    # whereas the denominator grows by less than 4.
    t = 2
    check(2**(3*t) >= 4 * (1 + 2**(2*t-1)), "star estimate")
    check(2 * survival > 1, "survival gain")
    return survival


def run():
    n0 = 256
    k0 = 2**n0
    h0 = Q(1, 2**32)
    # T <= (n+16)/16 <= n/15. The last inequality improves with n.
    check(15 * (n0 + 16) <= 16 * n0, "upper endpoint for T")
    # A <= 2^(n/5), R <= A n/4.
    uniform_tail(Q(1, 16), 2, 3, 5, n0, Q(1, 4))
    survival = filters()
    # With at most n bands the root and log terms together cost at most
    # (8(n+1)+16) n^3 * 2^(-3n/10).
    check(8*(n0 + 1) + 16 <= 9*n0, "polynomial prefactor")
    tiny = Q(1, 2**41)
    uniform_tail(Q(9), 4, 3, 10, n0, tiny)
    # t^(1/t) <= 3/2 for t >= 2. At t=2 check the base case and
    # bound the consecutive ratio (t+1)/t by its largest value.
    check(2 <= Q(3, 2)**2 and Q(2+1, 2) <= Q(3, 2), "root factor")
    # 2^i >= i+1. Hence sum alpha_i <= 12 * sum 2^(-15(i+1)).
    series = Q(17*12, 2**15 - 1)
    geometric = powers(32)
    check(geometric < Q(1, 300000), "sum of small powers")
    # The initial integral contributes h/k. Private reservations cost
    # 2/k + 1.98 h, and the two final repairs cost at most 2/k.
    other = h0/k0 + Q(4, k0) + Q(198, 100)*h0
    total = series + tiny + geometric + other
    check(total < Q(1, 160), "total loss")
    print("Survival fraction at least", survival)
    print("Independence gain at least", 2*survival)
    print("Upper bound for sampling rates", upper(series))
    print("Upper bound for root and logarithm terms", upper(tiny))
    print("Upper bound for powers of h", upper(geometric))
    print("Upper bound for remaining costs", upper(other))
    print("Upper bound for the fraction spent", upper(total))
    # These are failures of deliberately weakened sufficient estimates.
    check(Q(17*12, 2**14 - 1) > Q(1, 100), "band exponent control")
    check(powers(20) > Q(1, 100), "power cutoff control")
    check(2*(survival - Q(1, 8)) <= 1, "survival control")
    print("Three numerical sensitivity checks passed")


if __name__ == "__main__":
    run()

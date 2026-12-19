"""Verify the printed ranges, exact margins, and the series in Section 14."""
from fractions import Fraction as Q
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def table(text):
    tab = text.split("\\cmidrule(l){7-12}\n")[1].split("\\bottomrule")[0]
    parts = [[], []]
    for line in tab.strip().splitlines():
        check(line.endswith("\\\\"), "row end")
        fields = line[:-2].split("&")
        check(len(fields) == 12, "table width")
        for j, left in enumerate([0, 6]):
            group = fields[left:left+6]
            if any(group):
                parts[j].append(tuple(Q(x.strip("$")) for x in group))
    return parts[0] + parts[1]


def verify(rows, data, costs):
    check(len(rows) == len(data) == len(costs) == 43, "length")
    for row, parameters, result in zip(rows, data, costs):
        K, U, degree, num, den, price, p = parameters
        check(result[:2] == [K, U], "output interval")
        expected = (K, degree, Q(num, den), price, p, result[3])
        check(row == expected, "printed parameters or margin")
        check(sum(result[4:]) == 330, "number of cells")
        P = Q(price, 100*K)
        h = P*(p+1)**2/(2*p+1)
        margin = (K-Q(201, 100))*P - h**12 - Q(101, 100) - Q(result[2], 10**15)
        check((margin*10**6)//1 == result[3] > 0, "rounding")


def series():
    # Sum the terms 8 t A h^floor(t/2) and 4 t A^2 h^(1+floor(t/2))
    # over all t >= 2, using t = 2 j + r with j >= 1, r = 0 or 1.
    h = Q(1, 2**32)
    total = Q(0)
    for r in (0, 1):
        for factor, exponent in ((8, 3), (4*h, 6)):
            ratio = 2**(2*exponent) * h
            check(2*ratio <= Q(1, 2**19), "geometric ratio")
            subtotal = (2*ratio/(1-ratio)**2 + r*ratio/(1-ratio))
            total += factor * 2**(r*exponent) * subtotal
    check(total < Q(1, 10**5), "series estimate")
    # 24 L^4 2^(-3L/10) and L^2 2^(-3L/5) are decreasing from
    # L=256, by their logarithmic derivatives and log 2 >= 1/2.
    L = 256
    check(Q(4, L) < Q(3, 20) and Q(2, L) < Q(3, 10), "derivatives")
    check((24 * L**4 * 2**35)**10 < 2**(3*L), "small error")
    check((L**2)**5 < 4**5 * 2**(3*L), "degree")
    bound = Q(272, 2**15-1) + Q(1, 2**35) + Q(1, 10**5) + Q(5, 2**L) + 2*h
    check(bound < Q(1, 100), "total error")
    print("Sum of the two series", total)
    print("Loss below 0.01 by at least", int((Q(1, 100)-bound)*10**9), "billionths")


if __name__ == "__main__":
    path = Path(__file__).parent
    text = (path.parent / "paper.tex").read_text(encoding="utf-8")
    inputs = [tuple(map(int, x.split())) for x in (path / "ranges.txt").read_text().splitlines()]
    outputs = [list(map(int, x.split())) for x in
               (path / "prices.out").read_text().splitlines()[2:45]]
    verify(table(text), inputs, outputs)
    for old, new in (("4865&", "4866&"), ("$1/92$&270", "$1/93$&270"),
                     ("&0.0015&300", "&0.015&300")):
        try:
            verify(table(text.replace(old, new)), inputs, outputs)
        except ArithmeticError:
            continue
        raise ArithmeticError("undetected table mutation")
    print("43 printed rows verified and three mutations rejected")
    series()

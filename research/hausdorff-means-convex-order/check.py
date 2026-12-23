"""Exact and high-precision tests for the page on Hausdorff means. Standard library only.

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb

getcontext().prec = 90
TINY = D(10) ** -60


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def power(x, y):                                  # x^y for a Decimal y
    return (D(y) * D(x).ln()).exp()


def matrix_row(moment, n):
    """Row n of the Hausdorff matrix, from the moments."""
    return [comb(n, k) * sum((-1) ** i * comb(n - k, i) * moment(k + i) for i in range(n - k + 1)) for k in range(n + 1)]


def below(small, large, rows, tiny=TINY):
    """Compare all rows n <= rows on all convex sequences: the double partial sums of the difference must be >= 0
    and the last single and double sum must vanish (lemma of Levin and Steckin, Lemma 1 of the paper)."""
    for n in range(1, rows + 1):
        a = b = 0
        for x, y in zip(matrix_row(small, n), matrix_row(large, n)):
            a += y - x
            b += a
            if b < -tiny:
                return False
        if abs(a) > tiny or abs(b) > tiny:
            return False
    return True


def table(f):
    """Store the values of f."""
    seen = {}

    def g(n):
        if n not in seen:
            seen[n] = f(n)
        return seen[n]
    return g


def cesaro(b):
    def f(n):
        r = b * 0 + 1
        for j in range(1, n + 1):
            r = r * j / (b + j)
        return r
    return table(f)


def hoelder(al):
    return table(lambda n: 1 / power(n + 1, al))


def gamma(a):
    return table(lambda n: a / (n + a))


def euler(m):
    return table(lambda n: m ** n if n else m * 0 + 1)


def beta(a, b):
    def f(n):
        r = F(1)
        for j in range(n):
            r = r * (a + j) / (a + b + j)
        return r
    return table(f)


def differences(seq):
    rows = [seq]
    while len(rows[-1]) > 1:
        r = rows[-1]
        rows.append([r[i] - r[i + 1] for i in range(len(r) - 1)])
    return rows


def rho(small, large, n):
    return (large(n + 2) - small(n + 2)) / ((n + 1) * (n + 2))


def main():
    # the example of the README: alpha = 1/2, row n = 2, x = (0, 0, 1)
    al = D("0.5")
    be = power(2, al) - 1
    ex = [gamma(1 / be)(2), hoelder(al)(2), cesaro(be)(2)]
    need(ex[0] < ex[1] < ex[2] and abs(ex[2] - (2 - D(2).sqrt())) < TINY and abs(ex[0] - 1 / (2 * D(2).sqrt() - 1)) < TINY
         and abs(ex[1] - 1 / D(3).sqrt()) < TINY, "example alpha = 1/2")
    print("alpha = 1/2, n = 2, x = (0,0,1): Gamma, Hoelder, Cesaro =", *(str(x)[:8] for x in ex))

    # (I)-(IX) for many real alpha
    alphas = ["0.05", "0.2", "0.35", "0.5", "0.7", "0.9", "0.99", "1", "1.01", "1.2", "1.5", "1.9", "2.5", "3.3", "4.7", "7.5"]
    rows, order = 14, 24
    for s in alphas:
        al = D(s)
        be = power(2, al) - 1
        c, h, g = cesaro(be), hoelder(al), gamma(1 / be)
        c2, g2, m2, m3 = cesaro(al), gamma(1 / al), 1 / (al + 1), al / (al + 1)
        if al >= 1:
            pairs = [("I", c, h), ("III", h, g), ("V", c2, g2)]
        else:
            pairs = [("II", h, c), ("IV", g, h), ("VI", g2, c2)]
        pairs += [("VII", euler(m2), c2), ("VIII", euler(1 / power(2, al)), h), ("IX", euler(m3), gamma(al))]
        for name, small, large in pairs:
            need(below(small, large, rows), f"({name}) for alpha = {s}")
            if al != 1:
                low = min(min(r) for r in differences([rho(small, large, n) for n in range(order)]))
                need(low > 0, f"total monotonicity in ({name}) for alpha = {s}")
                need(not below(large, small, 3), f"({name}) for alpha = {s} is strict")
    print(f"(I)-(IX): {len(alphas)} values of alpha, rows n <= {rows}, differences up to order {order - 1}: true")

    # Proposition 3, exact fractions
    count = 0
    for a, b, t in [(F(2), F(3), F(1, 2)), (F(5, 2), F(1, 3), F(1, 7)), (F(1), F(7, 2), F(2, 7)), (F(1, 2), F(1, 2), F(9, 10)),
                    (F(6), F(6), F(1, 6))]:
        need(below(beta(a, b), beta(a * t, b * t), 12, 0), f"C({a},{b}) against C({a * t},{b * t})")
        count += 1
    print(f"C(a, b) against C(c, d): {count} cases, exact: true")

    # the one zero of h' in the proof: (beta-1)/(alpha-1) > 1
    for s in alphas:
        al = D(s)
        if al != 1:
            need((power(2, al) - 2) / (al - 1) > 1, "quotient (beta-1)/(alpha-1)")

    # Problem 4, exact fractions
    a = table(lambda n: F(1 + 3 ** n, 2 * 4 ** n))
    b = table(lambda n: F(1) if n == 0 else F(1, 6) + F(2, 3) / 2 ** n)
    mu, nu = [(F(1, 4), F(1, 2)), (F(3, 4), F(1, 2))], [(F(0), F(1, 6)), (F(1), F(1, 6)), (F(1, 2), F(2, 3))]
    size = 40
    for n in range(size):
        need(a(n) == sum(w * t ** n for t, w in mu) and b(n) == sum(w * t ** n for t, w in nu), "moments")
        need(a(n) <= b(n), "a_n <= b_n")
    da, db = differences([a(n) for n in range(size)]), differences([b(n) for n in range(size)])
    need(a(0) == b(0) and a(1) == b(1), "equal first terms")
    need(all(x >= 0 for r in da + db for x in r), "a and b totally monotonic")
    need(all(da[n][0] <= db[n][0] for n in range(size)), "differences at 0")
    r = [rho(a, b, n) for n in range(size)]
    need(r[3:7] == [F(7, 2048), F(1081, 368640), F(41, 16384), F(23437, 11010048)], "rho_3, ..., rho_6")
    dr = differences(r)
    need(dr[3][3] == F(-11, 18350080), "third difference of rho at 3")
    first = min((n + k, n, k) for n in range(size) for k in range(size - n) if dr[n][k] < 0)
    need(first == (6, 3, 3), "first negative difference")
    print("Problem 4: hypotheses hold up to order", size - 1, "and the third difference of rho at 3 is", dr[3][3])
    x = [max(k - 4, 0) for k in range(9)]
    left, right = (sum(u * v for u, v in zip(matrix_row(m, 8), x)) for m in (a, b))
    need(left == F(16907, 16384) and right == F(33, 32) and left > right, "row 8")
    print("row 8, x_k = max(k-4, 0):", left, ">", right)
    print("ALL TESTS PASSED")


main()

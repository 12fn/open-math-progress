"""Closed formulas for the total with fugacity xi, compared with the list of all tableaux. Exact rational numbers.

(4)  the sum of n + 1 terms (Cho and others, arXiv:2606.14241, Theorem 4.15, one row),
(S)  the double sum of Theorem 6.3 of Corteel and Williams, arXiv:1505.00843v3, as printed and with corrections,
(I)  the direction of the square roots in Corollary 6.2 there, by the first moment (r = 0, n = 1).
"""
import random
from fractions import Fraction as F
from tableaux import total

random.seed(1224)


def rnd():
    return F(random.choice((-1, 1)) * random.randint(2, 29), random.randint(30, 47))


def poch(x, q, n):
    p = F(1)
    for i in range(n):
        p *= 1 - x * q**i
    return p


def binom(m, k, q):          # Pascal's rule, no division
    if k < 0 or k > m:
        return F(0)
    return F(1) if k in (0, m) else binom(m - 1, k - 1, q) + q**k * binom(m - 1, k, q)


def h(m, ys):                # complete homogeneous symmetric polynomial
    row = [F(1)] + [F(0)] * m
    for y in ys:
        for i in range(1, m + 1):
            row[i] += y * row[i - 1]
    return row[m]


def rates(a, b, c, d, q):
    al, be = (1 - q) / ((1 + a) * (1 + c)), (1 - q) / ((1 + b) * (1 + d))
    return al, be, -a * c * al, -b * d * be


def formula_T(n, r, a, b, c, d, q, xi):
    al, be, _, _ = rates(a, b, c, d, q)
    y = [1 + xi + a * q**i + xi / (a * q**i) for i in range(n + r + 1)]
    return (al * be / (1 - q))**n * sum(
        (-xi / a)**s * q**(-r * s - s * (s - 1) // 2) * binom(r + s, s, q) * poch(a * b * q**r, q, s)
        * poch(a * c * q**r / xi, q, s) * poch(a * d * q**r, q, s) * poch(a * b * c * d * q**(2 * r + s), q, n - s)
        * h(n - s, y[:r + s + 1]) for s in range(n + 1))


def formula_S(n, r, a, b, c, d, q, xi, first, second):
    """first: (abcd; q) instead of (abcdq; q). second: (a^2/xi)^(-j) instead of a^(-2j)."""
    al, be, ga, de = rates(a, b, c, d, q)

    def G(N):
        s = F(0)
        for k in range(r, N + 1):
            f = binom(k, r, q) * poch(a * b * q**r, q, k - r) * poch(a * c * q**r / xi, q, k - r) \
                * poch(a * d * q**r, q, k - r) / poch(a * b * c * d * (1 if first else q), q, k + r)
            for j in range(k + 1):
                s += f * q**(k - j * j) * a**(-2 * j) * (xi**j if second else 1) \
                    * (1 + xi + a * q**j + xi / (a * q**j))**N \
                    / (poch(q, q, j) * poch(xi * q**(1 - 2 * j) / a**2, q, j)
                       * poch(q, q, k - j) * poch(a**2 * q**(2 * j + 1) / xi, q, k - j))
        return s
    p = F(1)
    for i in range(2 * r, n + 2 * r):
        p *= al * be - ga * de * q**i
    return p / (1 - q)**n * G(n + r) / G(r)


sizes = [(n, r) for r in range(4) for n in range(1, 5) if n + r <= 5]
good = 0
for n, r in sizes:
    for xi in (F(1), rnd(), rnd()):
        a, b, c, d, q = (rnd() for _ in range(5))
        assert formula_T(n, r, a, b, c, d, q, xi) == total(n, r, *rates(a, b, c, d, q), q, xi)
        good += 1
print("(4) agrees with the tableaux in all %d cases, n + r <= 5, two thirds of them with xi not 1" % good)
good = 0
for n, r in sizes:           # q = -1, no pole
    a, b, c, d, xi = (rnd() for _ in range(5))
    assert formula_T(n, r, a, b, c, d, F(-1), xi) == total(n, r, *rates(a, b, c, d, F(-1)), F(-1), xi)
    good += 1
print("(4) agrees at q = -1 in all %d cases, xi not 1" % good)
small = [(n, r) for n, r in sizes if n + r <= 4]
for unit in (True, False):
    for first in (False, True):
        for second in (False, True):
            ok = 0
            for n, r in small:
                a, b, c, d, q = (rnd() for _ in range(5))
                xi = F(1) if unit else rnd()
                ok += formula_S(n, r, a, b, c, d, q, xi, first, second) == total(n, r, *rates(a, b, c, d, q), q, xi)
            print("(S) xi %s 1, (%s; q), %s: agrees in %d of %d cases" % (
                "=" if unit else "not", "abcd" if first else "abcdq", "(a^2/xi)^(-j)" if second else "a^(-2j)", ok, len(small)))
ok = {"printed": 0, "exchanged": 0}
for _ in range(10):
    a, b, c, d, q, t = (rnd() for _ in range(6))     # t = square root of xi
    al, be, ga, de = rates(a, b, c, d, q)
    for name, (A, B, C, D) in (("printed", (a * t, b / t, c * t, d / t)), ("exchanged", (a / t, b * t, c / t, d * t))):
        mean = (A + B + C + D - A * B * C - A * B * D - A * C * D - B * C * D) / (1 - A * B * C * D)
        ok[name] += (al * be - ga * de) / (1 - q) * (1 + t * t + t * mean) == total(1, 0, al, be, ga, de, q, t * t)
print("(I) first moment, r = 0: with a sqrt(xi), b/sqrt(xi), ... as printed %(printed)d of 10, "
      "with a/sqrt(xi), b sqrt(xi), ... %(exchanged)d of 10" % ok)

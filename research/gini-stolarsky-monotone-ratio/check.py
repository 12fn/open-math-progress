"""Checks for the page on Gini and Stolarsky means. Needs mpmath, about 10 seconds.

Parts 1 to 4 and 6 use exact fractions. Parts 5 and 7 are numerical tests with 50 digits."""
import random
from fractions import Fraction as F
from math import comb

from mpmath import cosh, exp, log, mp, mpf, nstr, sinh, sqrt

mp.dps = 50


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)


# 1. The example by hand: the fifth derivative in the proof of Lemma 5.8 of the source
def fifth(s, t, p, q):
    """scaled to s + t = 1, p + q = 3"""
    s, t, p, q = map(F, (s, t, p, q))
    need(p + q == 3 * (s + t), "critical line")
    c = s + t
    s, t, p = s / c, t / c, p / c
    return (p - 1) * (p - 2) + 5 * s * (1 - s)


rnd = random.Random(1)
for _ in range(300):
    s, t, q = (F(rnd.randint(0, 40), rnd.randint(1, 9)) for _ in range(3))
    p = 3 * (s + t) - q
    if s + t:
        need(4 * (s + t)**2 * fifth(s, t, p, q) == (p - q)**2 - (s * s + t * t - 18 * s * t), "the condition in its short form")
print("fifth derivative for s/t = 17, p = q:", fifth(17, 1, 27, 27), "   for s/t = 18, p = q:", fifth(18, 1, F(57, 2), F(57, 2)))
print("printed bounds: ", nstr((sqrt(5) - 2) / 4, 6), nstr(4 * (sqrt(5) + 2), 6))
print("correct bounds: ", nstr(9 - 4 * sqrt(5), 6), nstr(9 + 4 * sqrt(5), 6))
need((sqrt(5) - 2) / 4 > mpf(11) / 189 > 9 - 4 * sqrt(5), "11/189 lies between the two lower bounds")


# 2. The power series of P(W): coefficient of W^n/n! as a polynomial in D = d^2 and E = e^2
def coef(n):
    c = {}

    def add(i, j, v):
        c[i, j] = c.get((i, j), 0) + v
    add(0, 0, -2**n)                                                     # -sinh 2W
    for j in range(0, n + 1, 2):
        add(0, j // 2, -comb(n, j))                                      # -sinh W cosh eW
        add(j // 2, 0, -comb(n, j) * 3**(n - j))                         # -sinh 3W cosh dW
    for j in range(1, n + 1, 2):
        add((j - 1) // 2, 0, comb(n, j) * 3**(n - j))                    # +sinh dW cosh 3W / d
        add((j - 1) // 2, (n - j) // 2, -comb(n, j))                     # -sinh dW cosh eW / d
        add(0, (j - 1) // 2, 3 * comb(n, j))                             # +3 sinh eW cosh W / e
        add((n - j) // 2, (j - 1) // 2, 3 * comb(n, j))                  # +3 sinh eW cosh dW / e
    return {k: v for k, v in c.items() if v}


def closed(n, d, e):
    h = F(1, 2)
    return (h * (1 / d - 1) * (3 + d)**n - h * (1 / d + 1) * (3 - d)**n - 2**n
            + (3 / (2 * e) - h) * (1 + e)**n - (3 / (2 * e) + h) * (1 - e)**n
            + (3 / (2 * e) - 1 / (2 * d)) * (d + e)**n - (3 / (2 * e) + 1 / (2 * d)) * (d - e)**n)


def value(c, D, E):
    return sum(v * D**i * E**j for (i, j), v in c.items())


need(coef(1) == {} and coef(3) == {}, "a_1 = a_3 = 0")
# 4 (9 - E)(4 + E - 5D) = 144 + 20 E - 180 D - 4 E^2 + 20 D E
need(coef(5) == {(0, 0): 144, (0, 1): 20, (1, 0): -180, (0, 2): -4, (1, 1): 20}, "a_5")
for n in range(1, 40, 2):
    for d, e in ((F(1, 3), F(6, 5)), (F(19, 20), F(3, 7)), (F(1), F(5, 2))):
        need(value(coef(n), d * d, e * e) == closed(n, d, e), "closed form of a_n")
print("a_1 = a_3 = 0, a_5 = 4 (9 - E)(4 + E - 5D), closed form of a_n: exact")

# 3. Case 1 (e = 0) and the bound B_n
for n in range(5, 200, 2):
    c = coef(n)
    row = [c.get((i, 0), 0) for i in range((n - 1) // 2 + 1)]
    need(row[0] == (n - 3) * 3**(n - 1) + 3 * n - 1 - 2**n and row[-1] == 0, "ends of the row")
    need(all(row[i] == comb(n, 2 * i) * 3**(n - 2 * i - 1) * (F(n - 2 * i, 2 * i + 1) - 3)
             for i in range(1, (n - 1) // 2)), "middle of the row")
    signs = [v > 0 for v in row if v]
    need(signs == sorted(signs, reverse=True) and signs[0], "one change of sign, from + to -")
    need(value(c, F(4, 5), F(0)) >= 0, "a_n(4/5, 0) >= 0")


def B7(a, b):
    """lower bound of B_7 on a <= d <= b"""
    return F(1, 2) * (1 / b - 1) * (3 + b)**7 - F(1, 2) * (1 / a + 1) * (3 - a)**7 - 128


a0, a1, a2 = F(894, 1000), F(93, 100), F(96, 100)
need(a0 * a0 < F(4, 5), "0.894 < 2/sqrt(5)")
need(B7(a0, a1) > 200 and B7(a1, a2) > 20, "B_7 > 0")
print("B_7 >=", round(float(B7(a0, a1)), 1), "on [0.894, 0.93] and >=", round(float(B7(a1, a2)), 1), "on [0.93, 0.96]")

# 4. a_n >= 0 at a grid of points of the region 5D <= 4 + E, 0 <= E <= 9
for n in range(5, 60, 2):
    c = coef(n)
    for i in range(0, 31):
        E = F(9 * i, 30)
        top = min(F(1), (4 + E) / 5)
        for j in range(0, 25):
            need(value(c, top * F(j, 24), E) >= 0, f"a_{n} >= 0")
print("a_n >= 0 at all grid points of the region, 5 <= n < 60")
# negative parameters: e > 3
for n in range(1, 60, 2):
    for e in (F(31, 10), F(4), F(15, 2), F(50)):
        v = 2**n + F(1, 2) * ((1 - 3 / e) * (e + 1)**n - (1 + 3 / e) * (e - 1)**n)
        need(v == 0 if n in (1, 3) else v > 0, "coefficients for e > 3")
print("e > 3: coefficients 0 for n = 1, 3 and positive for 5 <= n < 60")


# 5. The means themselves
def logG(s, t, x):
    if s == t:
        return x**s * log(x) / (x**s + 1)
    return (log(x**s + 1) - log(x**t + 1)) / (s - t)


def logE(p, q, x):
    if p == q:
        return -1 / p + x**p * log(x) / (x**p - 1)
    if q == 0:
        return log((x**p - 1) / (p * log(x))) / p
    return log(q / p * (x**p - 1) / (x**q - 1)) / (p - q)


def increasing(s, t, p, q):
    """is log G - log E increasing along a grid of 180 points x > 1?"""
    s, t, p, q = map(mpf, (s, t, p, q))
    c = s + t
    s, t, p, q = s / c, t / c, p / c, q / c
    v = [logG(s, t, exp(w)) - logE(p, q, exp(w)) for w in (mpf(10)**(mpf(i) / 40 - 2) for i in range(180))]
    return all(y - x > -mpf(10)**-44 for x, y in zip(v, v[1:]))


need(increasing(17, 1, 27, 27) and not increasing(18, 1, 28.5, 28.5), "s/t = 17 and 18")
print("G/E for p = q: increasing for s/t = 17, not increasing for s/t = 18 (numerical)")
tests = wrong = 0
while tests < 400:
    s, t = rnd.uniform(0.9, 1), rnd.choice((0, rnd.uniform(0, 0.12)))
    if rnd.random() < 0.2:
        p = rnd.uniform(3.05, 9) * (s + t)                    # q negative
    else:
        p = rnd.uniform(1.5, 3) * (s + t) if rnd.random() < 0.5 else rnd.uniform(1.5, 2.05) * (s + t)
    q = 3 * (s + t) - p
    crit = ((p - q)**2 - (s * s + t * t - 18 * s * t)) / (s + t)**2
    if abs(crit) < 0.004 or abs(q) < 1e-3 or abs(p - q) < 1e-3:
        continue
    tests += 1
    wrong += increasing(s, t, p, q) != (crit >= 0)
print("random parameters:", tests, "tests against the condition, mismatches:", wrong)
need(wrong == 0, "numerical test of Theorem 1")

# 6. Theorem 3: the coefficients b_n for a grid of d
for k in range(1, 200):
    d = F(k, 200)
    al, be = 1 + d, 1 - d
    b = [d * n * (be * al**(n - 1) + al * be**(n - 1)) - al**n + be**n - (2 * d)**n for n in range(3, 61, 2)]
    r = [v / al**(n - 1) for v, n in zip(b, range(3, 61, 2))]
    need(b[0] == -16 * d**3 and all(x < y for x, y in zip(r[1:], r[2:])), "b_3 and the ratios r_n")
print("remark 5.3: b_3 = -16 d^3 and r_n increasing from n = 5 on, for 199 values of d")


# 7. The two readings of Remark 5.3
def dg(d, w):
    """a positive multiple of the derivative of g_(1+d,1-d)(x) with respect to d, x = exp(w)"""
    al, be = 1 + d, 1 - d
    return d * w * (be * cosh(al * w) + al * cosh(be * w) + 2) - sinh(al * w) + sinh(be * w) - sinh(2 * d * w)


w = log(mpf(100))
print("x = 100, sign of the derivative in d:", *[f"d={d}: {'+' if dg(mpf(d), w) > 0 else '-'}" for d in ("0.1", "0.5", "0.7", "0.9")])
for d in ("0.01", "0.3", "0.5", "0.7", "0.9"):
    lo, hi = mpf(1), mpf(400)
    for _ in range(120):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if dg(mpf(d), m) > 0 else (m, hi)
    print(f"d = {d}: negative for x below {nstr(exp(lo), 6)}, positive above")

# 8. The formulas for the logarithmic derivatives, compared with difference quotients
for s, t, p, q in ((0.8, 0.2, 2.1, 0.9), (0.95, 0.05, 4.5, -1.5)):
    W = mpf("0.7")
    d, e = mpf(s) - mpf(t), mpf(p) - mpf(q)
    h = mpf(10)**-15
    Phi = (sinh(W) + sinh(d * W) / d) / (cosh(W) + cosh(d * W))
    R = (sinh(3 * W) - 3 / e * sinh(e * W)) / (cosh(3 * W) - cosh(e * W))
    s, t, p, q = map(mpf, (s, t, p, q))
    c1, c2 = s + t, (p + q) / 3
    for f, u, v, c, ref in ((logG, s, t, c1, Phi), (logE, p, q, c2, R)):
        num = (f(u / c, v / c, exp(2 * W + h)) - f(u / c, v / c, exp(2 * W - h))) / (2 * h)
        need(abs(2 * num - 1 - ref) < mpf(10)**-14, "formula for the logarithmic derivative")
print("formulas for the logarithmic derivatives agree with difference quotients")
print("ALL CHECKS PASS")

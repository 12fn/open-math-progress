"""Checks for the page. Standard Python only, well under a minute.
Exact fractions unless a line says "float". These are tests, not a proof."""
import cmath
import math
import random
from fractions import Fraction as F
from math import comb, factorial

random.seed(20211224)


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def taylor(n, r, c, at):
    """Coefficients (constant first) in y = x - at of the Taylor polynomial of x^n at c."""
    out = [F(0)] * (r + 1)
    for k in range(r + 1):
        for j in range(k + 1):
            out[j] += comb(n, k) * F(c) ** (n - k) * comb(k, j) * F(at - c) ** (k - j)
    return out


def diff(n, r, a, b, at):
    return [p - q for p, q in zip(taylor(n, r, b, at), taylor(n, r, a, at))]


def right(co):
    """Routh's rule: number of roots with positive real part, None if a pivot is 0."""
    c = [F(x) for x in reversed(co)]
    n = len(c) - 1
    up, low = c[0::2], c[1::2]
    low += [F(0)] * (len(up) - len(low))
    col = [up[0]]
    for _ in range(n):
        if low[0] == 0:
            return None
        col.append(low[0])
        up, low = low, [(low[0] * up[i + 1] - up[0] * low[i + 1]) / low[0]
                        for i in range(len(up) - 1)] + [F(0)]
    assert len(col) == n + 1
    return sum(x * y < 0 for x, y in zip(col, col[1:]))


def roots(co):
    """float: Durand-Kerner, the result is tested against the coefficients"""
    c = [complex(x / co[-1]) for x in co]
    n = len(c) - 1
    s = max(abs(x) ** (1 / (n - i)) for i, x in enumerate(c[:-1]))
    z = [s * cmath.rect(1, 0.4 + 2 * math.pi * k / n) for k in range(n)]
    for _ in range(3000):
        step = 0
        for i in range(n):
            v = 0
            for x in reversed(c):
                v = v * z[i] + x
            for j in range(n):
                if j != i:
                    v /= z[i] - z[j]
            z[i] -= v
            step = max(step, abs(v))
        if step < 1e-15 * s:
            break
    back = [1 + 0j]
    for w in z:
        back = [(back[i - 1] if i else 0) - w * (back[i] if i < len(back) else 0)
                for i in range(len(back) + 1)]
    assert max(abs(x - y) for x, y in zip(back, c)) < 1e-8 * max(abs(x) for x in c)
    return sorted(z, key=lambda w: (round(w.real, 9), w.imag))


# self-test of the two root tools
assert right([-6, 11, -6, 1]) == 3 and right([6, 11, 6, 1]) == 0 and right([F(5), -2, 1]) == 2
assert right([-6, -5, 2, 1]) == 1                                  # (y-2)(y+1)(y+3)
for _ in range(200):
    z = [random.randint(-9, 9) or 1 for _ in range(6)]
    co = [F(1)]
    for w in z:
        co = [(co[i - 1] if i else 0) - w * (co[i] if i < len(co) else 0) for i in range(len(co) + 1)]
    assert right(co) in (None, sum(w > 0 for w in z))
print("0. Routh's rule agrees with 200 products of linear factors")

# 1. the small example and the integral formula
assert diff(3, 2, 1, 4, 0) == [63, -45, 9]
z = roots(diff(3, 2, 1, 4, 0))
assert abs(z[1] - (2.5 + 1j * math.sqrt(3) / 2)) < 1e-9


def by_integral(n, r, a, b, x):
    """(1/r!) times the integral of f^(r+1)(t) (x-t)^r for f = t^n, exact"""
    lead = F(factorial(n), factorial(n - r - 1) * factorial(r))
    return lead * sum(comb(r, i) * F(x) ** (r - i) * (-1) ** i
                      * F(b ** (n - r + i) - a ** (n - r + i), n - r + i) for i in range(r + 1))


for n, r, a, b in ((3, 2, 1, 4), (7, 4, 2, 3), (12, 7, 1, 10), (9, 8, 1, 2)):
    for x in (-3, 0, 1, 5):
        assert sum(c * F(x) ** i for i, c in enumerate(diff(n, r, a, b, 0))) == by_integral(n, r, a, b, x)
print("1. f = x^3, r = 2, a = 1, b = 4: 9x^2 - 45x + 63; the integral formula is right")

# 2. even r: random weights. D = sum of w_i (x - t_i)^r, with weights inside the interval
for r in (2, 4, 6, 8, 10):
    for _ in range(300):
        t = [-0.5, 0.5] + [random.random() - 0.5 for _ in range(random.randint(1, 4))]
        w = [random.random() ** 4 + 1e-3 for _ in t]
        co = [sum(u * comb(r, j) * (-s) ** (r - j) for u, s in zip(w, t)) for j in range(r + 1)]
        z = roots(co)
        assert all(abs(u.imag) > 1e-9 for u in z)
        assert any(-0.5 < u.real < 0.5 for u in z)
print("2. float: even r = 2 to 10, 1500 random weights: no real root, some pair inside")
# the statement needs even r and is not true for all pairs
assert right(diff(13, 6, 1, 10, 10)) == 2


# 3. odd r >= 5
# 3a. the identities of the proof. A polynomial identity that is right on a grid with more points
# in every direction than its degree is right everywhere. All are multiplied by u v or u + v.
def on_grid(test):
    grid = [F(k) for k in range(1, 8)]
    return all(test(u, v, p, q) for u in grid for v in grid for p in grid for q in grid)


def B(r, u, v, p, q):
    return F(r - 1, 4) * (p - q) ** 2 - F(r - 2, 3) * (u + v) * (p * p / v + q * q / u)


def K(u, v, p, q):
    return 2 * p * q + u / v * p * p + v / u * q * q


def G(u, v, p, q):
    return (1 + 2 * u / v) * p * p + (1 + 2 * v / u) * q * q + 2 * p * q + u * (u + v) * (p - q)


def H(u, v, p, q):
    return ((2 + 4 * u / v) * p * p + (2 + 4 * v / u) * q * q + 4 * p * q
            - (v * v - u * u) * (p - q) - (u + v) ** 4 / 8)


def upper(r, u, v):
    return -(r - 1) * (F(r - 5, 12) * (u * u + v * v) + F(r + 1, 6) * u * v)


assert on_grid(lambda u, v, p, q: B(5, u, v, p, q) == -K(u, v, p, q))
for r in (5, 7, 9):                                               # linear in r
    assert on_grid(lambda u, v, p, q: -B(r, u, v, p, q) == F(r - 5, 12) * (p * p + q * q)
                   + F(r - 1, 2) * p * q + F(r - 2, 3) * (u / v * p * p + v / u * q * q))
assert on_grid(lambda u, v, p, q: G(u, v, p, q) == (q - p) ** 2 - u * (u + v) * (q - p) + 2 * K(u, v, p, q))
assert on_grid(lambda u, v, p, q: H(u, v, p, q) == 2 * (p - q) ** 2 - (v * v - u * u) * (p - q)
               - (u + v) ** 4 / 8 + 4 * K(u, v, p, q))
grid = [F(k) for k in range(1, 12)]
for u in grid:
    for v in grid:
        assert (u * u + 4 * u * v + v * v) * (u * u + v * v) + 4 * u * u * v * v == (u + v) ** 4
        assert H(u, v, v * v, u * u) == F(7, 8) * (u + v) ** 4
        for r in (5, 7, 9):                      # without the factor r - 1 both sides are linear in r
            assert (r - 1) * B(r, u, v, v * v, u * u) == upper(r, u, v) * (u + v) ** 2
must_fail(lambda: on_grid(lambda u, v, p, q: B(7, u, v, p, q) == -K(u, v, p, q)))
must_fail(lambda: H(F(2), F(3), F(9), F(4)) == F(3, 4) * (F(2) + 3) ** 4)


# 3b. random measures: finitely many points t with weights w, exact fractions
def shifted(ts, ws, r, at):
    """Coefficients in y = x - at of the sum of w (x - t)^r"""
    return [comb(r, j) * sum(w * (at - t) ** (r - j) for t, w in zip(ts, ws)) for j in range(r + 1)]


def inside(ts, ws, r):
    """Number of roots (the real one too) with real part strictly between the end points"""
    a, b = min(ts), max(ts)
    beyond = right(shifted(ts, ws, r, b))
    before = right([c * (-1) ** j for j, c in enumerate(shifted(ts, ws, r, a))])
    return None if None in (beyond, before) else r - beyond - before


def measure(r):
    """Random measure with real root 0: the last weight is chosen so that the sum of w t^r is 0"""
    size = lambda: F(random.randint(1, 60), random.choice((1, 7, 60)))
    ts = [size() for _ in range(random.randint(1, 3))] + [-size() for _ in range(random.randint(1, 3))]
    ws = [F(random.randint(1, 99), 10 ** random.randint(0, 5)) for _ in ts]
    ws[-1] = F(1)
    rest = sum(w * t ** r for t, w in zip(ts[:-1], ws[:-1]))
    if rest <= 0:
        return measure(r)
    ws[-1] = -rest / ts[-1] ** r
    return ts, ws


def steps(ts, ws, r, sign=1):
    """Steps 2 and 3 of the proof. Both power sums are computed from the coefficients."""
    co = shifted(ts, ws, r, 0)
    s1 = -co[2] / co[1]
    s2 = s1 * s1 - 2 * co[3] / co[1]
    R = [sum(w * t ** (r - k) for t, w in zip(ts, ws) if t > 0) for k in range(4)]
    L = [sum(w * (-t) ** (r - k) for t, w in zip(ts, ws) if t < 0) for k in range(4)]
    assert co[0] == 0 and R[0] == L[0] > 0
    one, v, p, R3 = [x / R[0] for x in R]
    one, u, q, L3 = [x / L[0] for x in L]
    assert u >= 1 / -min(ts) and v >= 1 / max(ts)
    assert p >= v * v and q >= u * u and R3 >= p * p / v and L3 >= q * q / u
    assert s1 == sign * F(r - 1, 2) * (p - q) / (u + v)
    assert s2 == s1 * s1 - F((r - 1) * (r - 2), 3) * (R3 + L3) / (u + v)
    assert s2 <= (r - 1) * B(r, u, v, p, q) / (u + v) ** 2 <= upper(r, u, v)
    if r == 5:
        assert G(u, v, p, q) > 0 and G(v, u, q, p) > 0 and H(u, v, p, q) > 0
    return True


tested = 0
for r, many in ((5, 500), (7, 400), (9, 250), (11, 150), (13, 80), (15, 50)):
    for _ in range(many):
        ts, ws = measure(r)
        assert steps(ts, ws, r)
        k = inside(ts, ws, r)
        assert k is None or k >= 3 and k % 2 == 1
        tested += k is not None
assert steps([F(1), F(2), F(-1)], [F(1), F(1), F(33)], 5)
must_fail(lambda: steps([F(1), F(2), F(-1)], [F(1), F(1), F(33)], 5, sign=-1))
must_fail(lambda: all(steps(*measure(3), 3) for _ in range(50)))
must_fail(lambda: all(inside(*measure(3), 3) in (None, 3) for _ in range(200)))
print(f"3. odd r = 5 to 15, exact: the identities, and {tested} random measures: a pair inside each time;")
print("   for r = 3 the same tests fail, as they should")


# 4. r = 3: the example of the paper, f = x^(3/2), a = 1, b = 36, pair (33 +- 15 sqrt(291) i)/43
def binom(p, k):
    out = F(1)
    for i in range(k):
        out *= (F(p) - i) / (i + 1)
    return out


def half(c, at=0, r=3):                                           # c = square of an integer
    s = math.isqrt(c)
    out = [F(0)] * (r + 1)
    for k in range(r + 1):
        for j in range(k + 1):
            out[j] += binom(F(3, 2), k) * F(s) ** (3 - 2 * k) * comb(k, j) * F(at - c) ** (k - j)
    return out


d = [p - q for p, q in zip(half(36), half(1))]
m, s = F(33 ** 2 + 225 * 291, 43 ** 2), F(66, 43)                 # y^2 - s y + m
assert d == [x * d[3] for x in (-6 * m, m + 6 * s, -6 - s, 1)] and F(33, 43) < 1
assert [F(16 * 216, 5) * x for x in d] == [-9288, 1944, -324, 43]  # (x - 6)(43x^2 - 66x + 1548)
assert right([(-1) ** j * (p - q) for j, (p, q) in enumerate(zip(half(36, 1), half(1, 1)))]) == 2
print("4. r = 3, f = x^(3/2), a = 1, b = 36: roots 6 and (33 +- 15 sqrt(291) i)/43, real part < 1")


# 5. r = 2, 3, 4 and powers: moments and Hurwitz's criterion at both ends
def ends(n, r, a, b):
    """D in y = x - b, and D in y = a - x with positive leading coefficient"""
    left = [c * (-1) ** (j + r) for j, c in enumerate(diff(n, r, a, b, a))]
    return diff(n, r, a, b, b), left


worst = 0
cases = 0
RATIOS = ((1, 1000), (1, 20), (1, 4), (1, 2), (2, 3), (9, 10))
for n in range(3, 41):
    for a, b in RATIOS:
        for r in (2, 3, 4):
            if n < r + 1:
                continue
            for co in ends(n, r, a, b):
                assert right(co) == 0
                cases += 1
                c = [co[r - k] / co[r] / F(factorial(r), factorial(r - k)) for k in range(r + 1)]
                assert all(c[k] ** 2 >= c[k - 1] * c[k + 1] for k in range(1, r))
                if r == 4:
                    lhs, rhs = 72 * c[1] * c[2] * c[3], 36 * c[3] ** 2 + 24 * c[1] ** 2 * c[4]
                    assert 0 < rhs <= F(60, 72) * lhs
                    worst = max(worst, rhs / lhs)
must_fail(lambda: all(right(co) == 0 for co in ends(12, 7, 1, 10)))
print(f"5. f = x^n, n = 3 to 40, r = 2, 3, 4: all {cases} tests right;",
      f"largest ratio for r = 4: {float(worst):.3f} < 60/72")

# 6. every r >= 5: Newton's inequality fails for the odd part of the truncated binomial series


def newton_fails(n, m):
    return (m - 1) * comb(n, 2 * m - 1) ** 2 < 2 * m * comb(n, 2 * m - 3) * comb(n, 2 * m + 1)


for r in range(5, 60):
    m = (r - 1) // 2
    first = r + 9 if r >= 7 else 25
    assert all(newton_fails(n, m) for n in range(first, first + 200))
    assert all(newton_fails(n, m) == ((2 * m + 1) * (n - 2 * m + 3) * (n - 2 * m + 2)
               < 2 * (2 * m - 1) * (n - 2 * m + 1) * (n - 2 * m)) for n in range(r + 1, r + 60))
must_fail(lambda: newton_fails(24, 2))
must_fail(lambda: newton_fails(15, 3))
for r in range(5, 21):
    n = r + 9 if r >= 7 else 25
    assert right(diff(n, r, 1, 1000, 1000)) > 0
print("6. Newton's inequality fails for n >= r + 9 (r = 7 to 59) and n >= 25 (r = 5, 6);")
print("   Routh's rule finds roots with real part > b for r = 5 to 20, n of this kind, b/a = 1000")

# 7. the explicit example, twice
co = diff(12, 7, 1, 10, 10)
assert co[7] == 792 * (10 ** 5 - 1) == 79199208
assert right(co) == 2 and right(diff(12, 7, 1, 10, F(1019, 100))) == 2
assert right(diff(12, 7, 1, 10, F(1020, 100))) == 0
u, v = F(1968487673, 10 ** 10), F(11760839323, 2 * 10 ** 9)       # z0 = 10 + u + v i


def size2(co, u, v):
    """square of the absolute value at u + v i"""
    x = y = F(0)
    for c in reversed(co):
        x, y = x * u - y * v + c, x * v + y * u
    return x * x + y * y


assert size2(co, u, v) < (co[7] * u ** 7) ** 2
must_fail(lambda: size2(co, u, F(58804, 10000)) < (co[7] * u ** 7) ** 2)
print("7. n = 12, r = 7, a = 1, b = 10: two roots with real part between 10.19 and 10.20;")
print("   the value at one point is too small: ratio",
      round(math.sqrt(size2(co, u, v) / (co[7] * u ** 7) ** 2), 3))
print("   roots, float:", ", ".join(f"{10 + w.real:.4f}" + (f" +- {w.imag:.4f}i" if w.imag > 1e-6 else "")
                                  for w in roots(co) if w.imag > -1e-6))

# 8. small examples, and a search
print("8. examples with a = 1, float:")
for r, n, b in ((5, 24, 20), (6, 13, 10), (6, 15, 2), (7, 12, 10), (8, 12, 10), (9, 12, 20), (10, 14, 10)):
    co = diff(n, r, 1, b, b)
    assert right(co) == 2
    w = max(roots(co), key=lambda w: (w.real, w.imag))
    print(f"   r = {r:2d}, n = {n:2d}, b = {b:2d}: {b + w.real:.4f} +- {abs(w.imag):.4f} i")
bad = [(n, r) for n in range(6, 13) for r in range(5, n) for a, b in RATIOS + ((1, 10), (1, 6), (1, 100))
       if any(right(co) not in (0, None) for co in ends(n, r, a, b))]
assert min(n for n, _ in bad) == 12
none = [(n, r) for n in range(6, 13) for r in range(5, n) for a, b in RATIOS + ((1, 10), (1, 6), (1, 100))
        if any(right(co) is None for co in ends(n, r, a, b))]
assert not none
print("   nine ratios b/a, n = 6 to 12, all r from 5 to n - 1: failures only for n = 12, r =",
      sorted({r for _, r in bad}))
print("ALL TESTS PASS")

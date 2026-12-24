"""Checks for the page. Standard Python only, well under a minute.
Part 1 and the constants in part 4 are exact (fractions). Parts 2 and 3 use 40 decimal digits.
Lines with "float" use double precision. These are tests, not a proof."""
import math
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb

getcontext().prec = 42
PI = D("3.141592653589793238462643383279502884197169")
PLO, PHI = F(3141592653589793, 10 ** 15), F(3141592653589794, 10 ** 15)   # below and above pi
EPS = D(10) ** -34


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


# 1. two and three nodes, exact: q is the square of the quotient
def bound_fails(q, n, factor=1):
    """Is sqrt(q) - 1 above factor * pi^2/(12 kappa^2)? Exact, with an upper bound for pi."""
    return q > (1 + factor * PHI ** 2 / (12 * F(2 * n + 1, 2) ** 2)) ** 2


def moments(rule, n):
    """rule = [(x^2, weight)] for the nodes x > 0, and the weight of the node 0."""
    pos, w0 = rule
    return all(2 * sum(w * y ** k for y, w in pos) + (w0 if k == 0 else 0) == F(2, 2 * k + 1)
               for k in range(n))


assert moments(([(F(1, 3), F(1))], F(0)), 2)
assert moments(([(F(3, 5), F(5, 9))], F(8, 9)), 3)
must_fail(lambda: moments(([(F(1, 3), F(1))], F(0)), 3))
must_fail(lambda: moments(([(F(3, 5), F(8, 9))], F(5, 9)), 3))
z3 = 1 - F(5, 18)
assert z3 == F(13, 18)
assert bound_fails(F(1, 3) / F(1, 2) ** 2, 2) and bound_fails(F(3, 5) / z3 ** 2, 3)
must_fail(lambda: bound_fails(F(1, 3) / F(1, 2) ** 2, 2, F(6, 5)))       # 1.2 times the bound is enough
print("1. exact: the bound of Conjecture 3 fails for n = 2 and n = 3")
print("   n = 2:", round(2 / math.sqrt(3) - 1, 5), "against", round(math.pi ** 2 / 75, 5),
      "  n = 3:", round(math.sqrt(.6) * 18 / 13 - 1, 5), "against", round(math.pi ** 2 / 147, 5))


# 2. the nodes and weights with 40 digits
def legendre(n, x):
    p0, p1 = D(1), x
    for k in range(2, n + 1):
        p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
    return p1, n * (x * p1 - p0) / (x * x - 1)


def rule(n):
    """All nodes, increasing, and their weights."""
    pos = []
    for i in range(1, n // 2 + 1):
        x = D(math.cos(math.pi * (i - .25) / (n + .5)))
        for _ in range(5):
            p, d = legendre(n, x)
            x -= p / d
        p, d = legendre(n, x)
        assert abs(p / d) < EPS
        pos.append((x, 2 / ((1 - x * x) * d * d)))
    mid = [(D(0), 2 / legendre(n, D(0))[1] ** 2)] if n % 2 else []
    return [(-x, w) for x, w in pos] + mid + pos[::-1]


def quotients(n, data=None):
    """kappa^2 times the three relative differences, on the positive half."""
    r = data or rule(n)
    assert len(r) == n and all(a[0] < b[0] for a, b in zip(r, r[1:]))
    assert abs(sum(w for _, w in r) - 2) < EPS * n
    assert abs(sum(w * x * x for x, w in r) - D(2) / 3) < EPS * n
    k2 = (D(n) + D("0.5")) ** 2
    zb, al = [D(-1)], [D(0)]
    for x, w in r:
        zb.append(zb[-1] + w)
        al.append(al[-1] - 2 * x * w)
    assert all(zb[i] < r[i][0] < zb[i + 1] for i in range(n))            # interlacing, Conjecture 4
    c3 = [k2 * (r[i][0] * 2 / (zb[i] + zb[i + 1]) - 1) for i in range(n) if 2 * i + 1 > n]
    c7 = [k2 * (al[i] / (1 - zb[i] ** 2) - 1) for i in range(1, n) if 2 * i >= n]
    c6 = [k2 * (1 - (r[i - 1][0] + r[i][0]) / 2 / zb[i]) for i in range(1, n) if 2 * i > n]
    return c3, c7, c6


bad = rule(6)
bad[0], bad[5] = [(x, w + D("1e-20")) for x, w in (bad[0], bad[5])]
must_fail(lambda: quotients(6, bad))

C = PI ** 2 / 12
GAP3, GAP7 = PI ** 4 / 120, 7 * PI ** 4 / 720 - PI ** 2 / 48
NS = list(range(2, 201)) + [400]
print("2. 40 digits, n = 2 to 200, and 400. Columns: n; kappa^2 (x/z - 1) at the smallest positive")
print("   node (Conjecture 3); the same for Conjecture 7 at the centre; nodes where each bound fails")
keep, sharper = {}, True
for n in NS:
    c3, c7, c6 = quotients(n)
    k2 = (D(n) + D("0.5")) ** 2
    assert c3[0] > C and c7[0] > C                                      # both upper bounds fail
    assert max(c3) == c3[0] and max(c7) == c7[0]                        # the centre is the worst place
    assert min(c3) > 0 and min(c7) > 0                                  # both lower bounds hold
    assert all(0 < c < PI ** 2 / 6 for c in c6)                         # Conjecture 6 holds
    assert max(c3 + c7) / k2 < C / n ** 2                               # n^2 in place of kappa^2
    assert max(c3 + c7) / k2 < C / (k2 - 1)                             # even kappa^2 - 1
    assert max(c3 + c7) <= 25 * (2 / D(3).sqrt() - 1) / 4 + EPS             # the value for n = 2
    if n % 2 == 0:
        assert c3[0] - C > D("0.15") / k2                               # the theorem
    keep[n] = c3[0], c7[0], (c3[0] - C) * k2, (c7[0] - C) * k2
    if n in (2, 3, 4, 5, 6, 10, 20, 21, 40, 100, 101, 200, 400):
        f3, f7 = sum(c > C for c in c3), sum(c > C for c in c7)
        print(f"   {n:4d}   {c3[0]:.6f}   {c7[0]:.6f}   {f3} of {len(c3)}   {f7} of {len(c7)}")
print(f"   pi^2/12 = {C:.6f}. Both upper bounds fail for every n tested, always at the centre.")
print("   The lower bounds, Conjectures 4 and 6, and the bounds with n^2 for kappa^2 hold for these n.")
print("   The bounds with kappa^2 - 1 for kappa^2 hold as well.")
v = keep[100][0] / (D("100.5") ** 2)
assert f"{v:.10f} {C / D('100.5') ** 2:.10f}" == "0.0000814383 0.0000814304"
must_fail(lambda: all(keep[n][0] < C for n in NS))
must_fail(lambda: all(keep[n][0] / (n + D("0.5")) ** 2 < C / ((n + D("0.5")) ** 2 - D("0.98")) for n in NS))

# 3. the next term
print("3. kappa^2 times (value - pi^2/12) against the formal constants "
      f"{GAP3:.5f} and {GAP7:.5f}")
for n in (10, 20, 40, 100, 101, 200, 400):
    print(f"   {n:4d}   {keep[n][2]:.5f}   {keep[n][3]:.5f}")


def limit(j, const):
    """The differences to the constant fall like 1/kappa^2, for even and odd n."""
    for a, b in ((20, 40), (40, 80), (80, 160), (200, 400), (21, 41), (41, 101)):
        q = (keep[a][j] - const) / (keep[b][j] - const) / (D(2 * b + 1) / (2 * a + 1)) ** 2
        assert D("0.98") < q < D("1.02"), q
    return True


assert limit(2, GAP3) and limit(3, GAP7)
must_fail(lambda: limit(2, GAP3 * D("1.001")))
must_fail(lambda: limit(3, 7 * PI ** 4 / 720))
print("   the differences to these constants fall like 1/kappa^2, for even and for odd n")


# 4. the steps of the proof for even n
def f_ratio(k):
    """f(k+2)/f(k) with f(k) = (1 - 1/(8k^2))/k."""
    f = lambda t: (1 - 1 / (8 * t * t)) / t
    return f(k + 2) / f(k)


for j in range(1, 400):                                                 # step 2, n = 2j
    k = F(4 * j + 1, 2)
    lhs = (8 * (k + 2) ** 2 - 1) * k ** 3 * (k + F(3, 2)) ** 2
    rhs = (8 * k ** 2 - 1) * (k + 2) ** 3 * (k + F(1, 2)) ** 2
    assert lhs - rhs == F(11, 2) * k * k + 11 * k + 2
    assert ((k + F(1, 2)) / (k + F(3, 2))) ** 2 < f_ratio(k)
    a = F(comb(2 * j, j), 4 ** j) ** 2
    assert a > 2 / (PLO * k) * (1 - 1 / (8 * k * k))
must_fail(lambda: F(1, 4) > 2 / (PHI * F(5, 2)))                        # the factor 1 - 1/(8k^2) is needed

U = F(4, 81)
y = F(347, 1000)
sin_up = y - y ** 3 / 6 + y ** 5 / 120
cos_lo = 1 - y ** 2 / 2 + y ** 4 / 24 - y ** 6 / 720
assert PHI ** 2 / 4 / F(41, 2) < y ** 2 and (sin_up / cos_lo / y) ** 2 < F(1087, 1000)


def constants(cR, cA, cR1, cB, cE):
    """The five decimal numbers in step 4 of the proof."""
    b_lo, b_hi, d_lo = PLO ** 2 / 12, PHI ** 2 / 12, PLO ** 4 / 120
    assert F(1087, 1000) * PHI ** 2 / 32 < cR
    assert F(3, 64) + cR + (cR / 8 - F(1, 256)) * U <= cA
    assert F(1, 8) + cR * U <= cR1
    assert d_lo * (1 - 4 * cR1 * U) - 2 * cR1 * b_hi >= cB
    assert cB - cA * (1 + b_hi * U + cB * U ** 2) >= cE
    return True


good = [F(336, 1000), F(385, 1000), F(142, 1000), F(555, 1000), F(15, 100)]
assert constants(*good)
for i, new in enumerate((F(334, 1000), F(38, 100), F(14, 100), F(56, 100), F(16, 100))):
    must_fail(lambda: constants(*[new if i == j else g for j, g in enumerate(good)]))

for n in (4, 6, 10, 20, 40):                                            # float: the whole chain
    x, w = map(float, rule(n)[n // 2])
    k, psi, a = n + .5, math.asin(x), (comb(n, n // 2) / 2 ** n) ** 2
    Q, u = k * k + .25 + math.tan(psi) ** 2 / 4, 1 / k ** 2
    R = 1 - u / 8 - .336 * u * u
    assert math.pi / 2 / math.sqrt(k * k + .25) >= psi >= math.pi / 2 / math.sqrt(Q) >= math.pi * R / 2 / k
    vp2 = 2 * math.cos(psi) / w
    assert vp2 >= (k * k + .25) * a >= (k * k + .25) * 2 / math.pi / k * (1 - u / 8)
    assert abs(math.tan(psi) * vp2 - 2 * x / w) < 1e-12
    low = math.tan(math.pi * R / 2 / k) * (k * k + .25) * 2 / math.pi / k * (1 - u / 8)
    assert 2 * x / w > low > 1 + math.pi ** 2 * u / 12 + .15 * u * u
print("4. the steps of the proof: the polynomial and the decimal numbers are right (exact),")
print("   the chain of inequalities is right for n = 4, 6, 10, 20, 40 (float)")
print("ALL TESTS PASS")

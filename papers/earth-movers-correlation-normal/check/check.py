"""Tests for the paper. Tests, not proofs. Needs numpy. Every group plants an error that has to be noticed.
Only pass/fail lines and rounded numbers are printed, so that the output does not depend on the version of numpy."""
import math
import random
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from itertools import product

import numpy as np

bad = 0


def report(name, ok, planted):
    """ok: the test passes. planted: list of results of the same test with a planted error; all have to fail."""
    global bad
    good = ok and not any(planted)
    bad += not good
    print(f"{'ok ' if good else 'BAD'} {name} | planted errors noticed: {sum(not p for p in planted)} of {len(planted)}")


# ---------------------------------------------------------------- 1. exact identities, rational numbers
rnd = random.Random(1)


def rat():
    return Q(rnd.randint(1, 60), rnd.randint(61, 120))


def identity1(swap=False):
    for _ in range(300):
        g, x, y = rat(), rat() * rnd.choice((-3, 1, 5)), rat() * rnd.choice((-2, 1, 4))
        t = g * rat()
        c = g * g - 2 * t * g + 1
        th = g * (g - t) / c
        if swap:
            th = 1 - th
        if (1 - th) * c * y * y + th * c * x * x / g ** 2 + t / g * (x - g * y) ** 2 != x * x - 2 * t * x * y + y * y:
            return False
    return True


def fixed_line(wrong=False):
    """rho = 2b/(1+b^2) > g > b: the angle identities of the vertical step."""
    n = 0
    while n < 300:
        b, g = rat(), rat()
        rho, s = 2 * b / (1 + b * b), (1 - b * b) / (1 + b * b)
        if not b < g < rho:
            continue
        n += 1
        a = (g - b) / (1 - g * b) if not wrong else (g - b) / (1 + g * b)
        tau, C = 2 * a / (1 + a * a), (1 - a * a) / (1 + a * a)
        k = (1 / g - rho) / s
        if not (0 <= tau < g and s < C and (rho - tau) / (C - s) == k and (1 / g - tau) / C == k):
            return False
    return True


report("identity for the quadratic form (Section 3), 300 exact cases", identity1(), [identity1(True)])
report("fixed line of the vertical step (Section 4), 300 exact cases", fixed_line(), [fixed_line(True)])


# ---------------------------------------------------------------- 2. the value
def h(al, r):
    return math.sqrt(1 + al * al) - math.sqrt(1 + al * al - 2 * r * al)


def value(r, g):
    s = math.sqrt(1 - r * r)
    if g <= r / (1 + s):
        return math.sqrt(1 - s)
    return (math.sqrt(1 + g * g) - math.sqrt(1 + g * g - 2 * r * g)) / (math.sqrt(2) * g)


def conj(r):
    return math.sqrt(1 - math.sqrt(1 - r * r))


def value_test(f):
    """The closed form is the maximum of h over [0,1/g]; bounds; monotone in g; Conjecture 1 exactly for g <= b."""
    for i in range(1, 40):
        r = i / 40
        b, last = r / (1 + math.sqrt(1 - r * r)), 9.
        for j in range(1, 41):
            g = j / 40
            top = max(h(k / 1000 / g, r) for k in range(1001)) / math.sqrt(2)
            v = f(r, g)
            if not (top - 1e-12 <= v <= top + 1e-4 and v <= last + 1e-12):
                return False
            if not 1 - math.sqrt(1 - r) - 1e-12 <= v <= conj(r) + 1e-12:
                return False
            if g > b + 1e-3 and not v < conj(r) - 1e-9:
                return False
            last = v
    return True


report("closed form, bounds, monotone in g", value_test(value), [value_test(lambda r, g: conj(r)), value_test(lambda r, g: value(r, 1))])
print("    rho = 1/2: g = 1 gives %.4f, g = 1/4 gives %.4f, conjectured %.4f; eCov for g = 1: %.6f"
      % (value(.5, 1), value(.5, .25), conj(.5), 2 / math.sqrt(math.pi) * value(.5, 1)))


# ---------------------------------------------------------------- 3. the splitting of the density at random points
def parts(x, y, t, g, plant=None):
    k = 1 / (2 * (1 - t * t))
    c = g * g - 2 * t * g + 1
    th = g * (g - t) / c
    if plant == "half":
        th = .5
    p = np.exp(-k * (x * x - 2 * t * x * y + y * y))
    D1, D2 = np.exp(-k * c * y * y), np.exp(-k * c * x * x / g ** 2)
    phi = th * p
    if plant != "plain":
        phi = phi + (1 - th) * np.maximum(p - D1, 0) - th * np.maximum(p - D2, 0)
    return p, phi, p - phi


def splitting(plant=None):
    rng = np.random.default_rng(1)
    worst = 0.
    for i in range(300):
        g = 1. if i % 5 == 0 else rng.uniform(.02, 1)
        t = min(.999, g * rng.random() ** (.2, 1, 3)[i % 3])
        if plant == "t>g":
            t = min(.999, 1.5 * g)
        y = rng.normal(size=4000) * (.3, 1, 3)[i % 3]
        x = g * y - rng.exponential(size=4000) * (.01, .3, 2)[i // 3 % 3]
        d = 1e-3 * rng.random(4000)
        use = None if plant == "t>g" else plant
        p, f, c = parts(x, y, t, g, use)
        up, right = parts(x, y + d, t, g, use)[1], parts(np.minimum(x + d, g * y), y, t, g, use)[2]
        worst = max(worst, (up - f).max(), (c - right).max(), (-f).max(), (-c).max())
    return bool(worst < 1e-12)


report("splitting of the density: signs and monotonicity, 1.2 million points", splitting(), [splitting(q) for q in ("half", "plain", "t>g")])


# ---------------------------------------------------------------- 4. the flux identity and the cost
def flux(t, g, a, b, c0, plant=False, step=.01, K=7.):
    """f = sin(ax+by+c0): the integral of f_xy p by the splitting, its exact value, and the cost of the flow."""
    y, r = np.arange(-K, K, step) + step / 2, np.arange(0, 2 * K, step) + step / 2
    Y, R = np.meshgrid(y, r, indexing="ij")
    X, e = g * Y - R, 1e-5
    n = 1 / (2 * math.pi * math.sqrt(1 - t * t))
    fy = (parts(X, Y + e, t, g)[1] - parts(X, Y - e, t, g)[1]) / (2 * e) * n
    cx = (parts(X + e, Y, t, g)[2] - parts(X - e, Y, t, g)[2]) / (2 * e) * n
    tot = 0.
    for S in ((1,) if plant else (1, -1)):
        G = np.cos(S * (a * X + b * Y) + c0) * S
        tot += (-a * G * fy - b * G * cx).sum() * step ** 2
    exact = -a * b * math.sin(c0) * math.exp(-(a * a + 2 * t * a * b + b * b) / 2)
    cost = 2 * (-fy + g * cx).sum() * step ** 2
    return bool(abs(tot - exact) < 1e-4 and abs(cost - math.sqrt(2 / math.pi) * g / math.sqrt(1 + g * g - 2 * t * g)) < 1e-4)


cases = ((.3, 1., 1, 1, .7), (.7, 1., 1, -.5, 1.), (.3, .6, .8, 1.2, .7), (.55, .6, 1, 1, 2.))
report("the flow has the right divergence and cost, 4 cases", all(flux(*q) for q in cases), [flux(*cases[0], plant=True)])


# ---------------------------------------------------------------- 5. Hermite coefficients and jumps
def hermite(m, x):
    """h_m(x) = H_m(x)/sqrt(m!) by the three-term recursion."""
    a, b = np.zeros_like(x), np.ones_like(x)
    for j in range(m):
        a, b = b, (x * b - math.sqrt(j) * a) / math.sqrt(j + 1)
    return b


def gauss(x):
    return np.exp(-x * x / 2) / math.sqrt(2 * math.pi)


def asymptotic(phase):
    w = 0.
    for m in (1000, 1001, 2000, 2001):
        for c in (0., .5, 1.538, 3.):
            lead = (2 / (math.pi * m)) ** .25 * math.exp(c * c / 4) * math.cos(math.sqrt(m + .5) * c - phase * m)
            w = max(w, abs(float(hermite(m, np.array([c]))[0]) - lead) * m ** .75 / math.exp(c * c / 4))
    return w < 3


def jumps(sign):
    """f(x) = x for |x| >= c, -x for |x| < c: sqrt(k) a_k = sum of jumps + (coefficient of f' with index k-1)."""
    c, n = 1.5381722545, 200000
    x = (np.arange(n) + .5) * (24 / n) - 12
    inside = np.abs(x) < c
    f, df = np.where(inside, -x, x), np.where(inside, -1., 1.)
    ok = True
    for k in (1, 2, 3, 5, 8, 21):
        ak = (f * hermite(k, x) * gauss(x)).sum() * 24 / n
        ends = np.array([-c, c])
        J = sign * 2 * c * (hermite(k - 1, ends) * gauss(ends)).sum()
        ok &= abs(math.sqrt(k) * ak - J - (df * hermite(k - 1, x) * gauss(x)).sum() * 24 / n) < 2e-3
        ok &= k != 1 or abs(ak) < 1e-3
    return bool(ok)


report("asymptotic formula for the Hermite polynomials, degree up to 2001", asymptotic(math.pi / 2), [asymptotic(math.pi / 3)])
report("jump formula for the coefficients, function with c = 1.538", jumps(1), [jumps(-1)])

# ---------------------------------------------------------------- 6. distance correlations of several orders
getcontext().prec = 90


def dcor(P, val, order):
    """Distance correlation from the definition: double centring. P is the joint law of the indices of the values."""
    n = len(val)
    o = Decimal(str(order))
    D = [[abs(u - v) ** o if u != v else Decimal(0) for v in val] for u in val]
    p, q = [sum(r) for r in P], [sum(P[i][j] for i in range(n)) for j in range(n)]

    def centre(w):
        m = [sum(D[i][j] * w[j] for j in range(n)) for i in range(n)]
        mm = sum(m[i] * w[i] for i in range(n))
        return [[D[i][j] - m[i] - m[j] + mm for j in range(n)] for i in range(n)]
    A, B = centre(p), centre(q)
    AP = [[sum(A[i][j] * P[j][l] for j in range(n)) for l in range(n)] for i in range(n)]
    PB = [[sum(P[i][k] * B[k][l] for k in range(n)) for l in range(n)] for i in range(n)]
    cov = sum(AP[i][l] * PB[i][l] for i in range(n) for l in range(n))
    va = sum(A[i][j] ** 2 * p[i] * p[j] for i in range(n) for j in range(n))
    vb = sum(B[i][j] ** 2 * q[i] * q[j] for i in range(n) for j in range(n))
    return float((max(cov, Decimal(0)) / (va * vb).sqrt()).sqrt())


def pair(orders, q, L, power=2):
    M = [Decimal(L) ** Decimal(str(2 * o)) for o in orders]
    e = [Decimal(L) ** Decimal(str(-round(o ** power, 9))) for o in orders]
    idx = list(product((0, 1), repeat=len(orders)))
    val = [sum((m for m, b in zip(M, u) if b), Decimal(0)) for u in idx]

    def w(u, v):
        r = Decimal(1)
        for a, b, ei, qi in zip(u, v, e, q):
            c = Decimal(repr(qi)) * ei * (1 - ei)
            r *= (ei if a else 1 - ei) * (ei if b else 1 - ei) + (c if a == b else -c)
        return r
    P = [[w(u, v) for v in idx] for u in idx]
    return np.array([dcor(P, val, o) for o in orders])


def orders_test(power=2):
    ok = True
    for orders, L, targets in (((.5, 1.), 10 ** 20, ((.9, .1), (.1, .9), (.5, .5))), ((1., 1.5), 10 ** 20, ((.9, .1), (.05, .95))),
                               ((.5, 1., 1.6), 10 ** 20, ((.9, .1, .6),))):
        for r in targets:
            z = np.array(r)
            for _ in range(8):                         # the map of the proof, z -> z - F(z) + r
                z = np.clip(z - pair(orders, [float(v) for v in z], L, power) + r, 0, 1)
            ok &= bool(np.abs(pair(orders, [float(v) for v in z], L, power) - r).max() < 1e-9)
    return ok


report("six prescribed vectors of distance correlations reached to 1e-9", orders_test(), [orders_test(1)])
print("ALL TESTS PASS" if not bad else "SOME TESTS FAILED")
sys.exit(bad > 0)

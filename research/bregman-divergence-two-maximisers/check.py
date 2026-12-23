"""Tests for the page on the maximiser of the Bregman divergence. Standard library only.

Part 1 uses exact fractions with proved bounds for the logarithm. Parts 2 to 4 use floating point numbers.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import math
import random
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- Part 1: the two numbers of the example, exact bounds ----------
def ln(x, terms=40):
    """Fractions (low, high) with low <= ln x <= high, from ln x = 2 artanh((x-1)/(x+1))."""
    y = (x - 1) / (x + 1)
    s = sum((y ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), F(0)) * 2
    rest = 2 * abs(y) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - y * y))
    return s - rest, s + rest


def beta(x):                                        # bounds for x ln x + x^4
    if x == 0:
        return F(0), F(0)
    low, high = ln(x)
    return x * low + x ** 4, x * high + x ** 4


def H(P):
    b = [beta(x) for x in P]
    return sum(x[0] for x in b), sum(x[1] for x in b)


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


U = (1, 1, -2)


def gain(P, s):                                     # H(P) - H(P - s u), a lower bound for B(P, F_u)
    Q = [p - s * u for p, u in zip(P, U)]
    need(sum(P) == 1 and sum(Q) == 1 and min(P) >= 0 and min(Q) >= 0, "both are probability vectors")
    return minus(H(P), H(Q)), Q


half = (F(1, 2), F(1, 2), F(0))
sym, Q = gain(half, F(1, 6))
need(Q == [F(1, 3)] * 3, "projection of (1/2, 1/2, 0)")
closed = tuple(x + F(19, 216) for x in ln(F(3, 2)))
need(sym[0] <= closed[1] and closed[0] <= sym[1], "closed form ln(3/2) + 19/216")
need(F(49342, 10**5) < sym[0] and sym[1] < F(49343, 10**5), "value at (1/2, 1/2, 0)")
other, Q = gain((F(7, 10), F(3, 10), F(0)), F(7, 50))
need(other[0] > F(5065, 10**4) and other[1] < F(5066, 10**4), "lower bound at (7/10, 3/10, 0)")
print("exact bounds: B(1/2, 1/2, 0) =", "%.6f," % float(sym[0]),
      "B(7/10, 3/10, 0) >= %.6f," % float(other[0]), "with Q = (" + ", ".join(map(str, Q)) + ")")


# ---------- Tools for general families, floating point ----------
class Beta:
    """beta' = a ln x + b x - k x^(-p) - sum w e^(-m x) + c x^3 with a, b, k, w, c >= 0 and 0 < p < 1.
    For c = 0 and (a, k) != (0, 0) beta'' is positive and strictly decreasing, and beta(0) is finite."""

    def __init__(self, a, b, k, p, exps, c=0.0):
        self.v = a, b, k, p, exps, c

    def f(self, x):
        a, b, k, p, exps, c = self.v
        return ((a * (x * math.log(x) - x) if x > 0 else 0.0) + b * x * x / 2 - k * x ** (1 - p) / (1 - p)
                + sum(w / m * math.exp(-m * x) for w, m in exps) + c * x ** 4 / 4)

    def d(self, x):
        a, b, k, p, exps, c = self.v
        if x <= 0:
            return -math.inf
        return a * math.log(x) + b * x - k * x ** -p - sum(w * math.exp(-m * x) for w, m in exps) + c * x ** 3


def random_beta(rng):
    return Beta(rng.choice((0.5, 1, 2)), rng.choice((0, rng.uniform(0, 4))), rng.choice((0, rng.uniform(0, 1))),
                rng.choice((0.3, 0.6)), [(rng.uniform(0, 3), rng.choice((0.5, 2, 8, 30))) for _ in range(rng.randint(0, 2))])


def divergence(bs, P, u):
    """(B, t): B = H(P) - min H(P - t u), from the definition, by bisection on the convex function of t."""
    low = max([-p / -v for p, v in zip(P, u) if v < 0])
    high = min([p / v for p, v in zip(P, u) if v > 0])
    for _ in range(45):
        t = (low + high) / 2
        slope = sum(-v * b.d(p - t * v) for b, p, v in zip(bs, P, u) if v)
        if slope < 0:
            low = t
        else:
            high = t
    t = (low + high) / 2
    return sum(b.f(p) - b.f(max(p - t * v, 0.0)) for b, p, v in zip(bs, P, u)), t


def climb(bs, u, P):
    """Pattern search on the whole simplex for a local maximum of B(., F_u), on the side t > 0."""
    P, n = list(P), len(P)
    best, step = divergence(bs, P, u)[0], 0.25
    while step > 1e-5:
        moved = False
        for i in range(n):
            for j in range(n):
                h = min(step, P[j])
                if i == j or h <= 0:
                    continue
                R = P[:]
                R[i] += h
                R[j] = P[j] - h if h < P[j] else 0.0
                v, t = divergence(bs, R, u)
                if t > 0 and v > best + 1e-13:
                    P, best, moved = R, v, True
        step = min(2 * step, 0.25) if moved else step / 3
    return P, best


def ends(bs, u, rng, starts):
    """The different end points of 'climb' from random starts on the side t > 0."""
    found = []
    while starts:
        x, y, part = [rng.expovariate(1) ** 2 for _ in u], [rng.expovariate(1) * (v > 0) for v in u], rng.random()
        P = [part * a / sum(x) + (1 - part) * b / sum(y) for a, b in zip(x, y)]
        if divergence(bs, P, u)[1] <= 1e-6:
            continue
        starts -= 1
        P, v = climb(bs, u, P)
        if all(max(abs(a - b) for a, b in zip(P, R)) > 1e-3 for R, _ in found):
            found.append((P, v))
    return sorted(found)


# ---------- Part 2: the example has two maximisers ----------
rng = random.Random(1)
quartic = [Beta(1, 0, 0, 0.5, [], 4.0)] * 3         # beta = x ln x - x + x^4; the term -x changes nothing in B
two = ends(quartic, U, rng, 8)
need(len(two) == 2, "two local maximisers in the example")
for P, v in two:
    print("climbing in the example ends at (%.4f, %.4f, %.4f)" % tuple(P), "with B = %.6f" % v)
P, v = two[1]
t = divergence(quartic, P, U)[1]
slope = t * (quartic[0].d(P[0] - t) - quartic[0].d(P[1] - t))
need(slope > 0.4, "kink of the function of u")
print("one-sided slopes of the best value when u is turned: at least %.3f on both sides" % slope)

# ---------- Part 3: decreasing second derivatives, random families, one maximiser ----------
families = 60
for r in range(families):
    n = rng.choice((3, 3, 4, 5))
    k = rng.randint(1, n - 1)                       # k positive entries of u, sometimes one entry 0
    u = [rng.uniform(0.05, 1) for _ in range(k)] + [-rng.uniform(0.05, 1) for _ in range(n - k)]
    if n >= 4 and k < n - 1 and rng.random() < 0.5:
        u[-1] = 0.0
    a, b = sum(x for x in u if x > 0), -sum(x for x in u if x < 0)
    u = [x / a if x > 0 else x / b for x in u]
    bs = [random_beta(rng) for _ in range(n)]
    one = ends(bs, u, rng, 3)
    need(len(one) == 1, "one maximiser in family %d" % r)
    need(all((x > 0) == (v > 0) for x, v in zip(one[0][0], u)), "support = positive part of u")
print("random families with decreasing second derivative:", families, "- all starts lead to one maximiser each,")
print("  and its support is the set where u > 0")


# ---------- Part 4: the function V of the proof is strictly concave ----------
def V(bs, u, t):
    """max of G_t(p) over p with sum 1 on the positive part of u, by bisection on the multiplier c."""
    plus = [(b, x) for b, x in zip(bs, u) if x > 0]

    def rest(b, x, c):                              # q > 0 with b'(q + t x) - b'(q) = c
        low, high = 0.0, 1.0
        if b.d(1 + t * x) - b.d(1.0) >= c:
            return 1.0
        for _ in range(50):
            q = (low + high) / 2
            if b.d(q + t * x) - b.d(q) > c:
                low = q
            else:
                high = q
        return (low + high) / 2
    low, high = -25.0, 25.0
    for _ in range(55):
        c = (low + high) / 2
        if sum(rest(b, x, math.exp(c)) for b, x in plus) > 1 - t:
            low = c
        else:
            high = c
    qs = [rest(b, x, math.exp((low + high) / 2)) for b, x in plus]
    return (sum(b.f(q + t * x) - b.f(q) for (b, x), q in zip(plus, qs))
            + sum(b.f(0.0) - b.f(-t * x) for b, x in zip(bs, u) if x < 0))


count = 0
for r in range(25):
    k, l = rng.randint(1, 4), rng.randint(1, 3)
    a, b = [rng.uniform(0.02, 1) for _ in range(k)], [rng.uniform(0.02, 1) for _ in range(l)]
    u = [x / sum(a) for x in a] + [-x / sum(b) for x in b]
    bs = [random_beta(rng) for _ in u]
    v = [V(bs, u, i / 16) for i in range(1, 16)]
    for i in range(1, 14):
        need(v[i + 1] - 2 * v[i] + v[i - 1] < 0, "V is strictly concave")
        count += 1
print("second differences of V:", count, "- all negative")
print("ALL TESTS PASSED")

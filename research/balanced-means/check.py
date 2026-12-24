"""Checks for the page on balanced means. Standard Python only: python3 check.py
Sections 1 to 3 use exact fractions. Section 4 uses floating point, so it is a test and not a proof."""
from fractions import Fraction as F
from math import cos, exp, log, pi, sin, sqrt
import random

random.seed(1)


def ok(name, good):
    print(("ok    " if good else "FAIL  ") + name)
    if not good:
        raise SystemExit(1)


def E(x, y, cut=2):
    """The example with fractions: p is the largest power of two up to the distance."""
    if x == y:
        return x
    x, y = min(x, y), max(x, y)
    p = F(1)
    while p > y - x:
        p /= 2
    while 2 * p <= y - x:
        p *= 2
    return min(x + p, y - p / cut)


def balanced(M, x, y):
    z = M(x, y)
    return M(M(x, z), M(z, y)) == z


print("1. The example with fractions")
ok("by hand: E(0,5) = 3, E(0,3) = 2, E(3,5) = 4, E(2,4) = 3",
   (E(F(0), F(5)), E(F(0), F(3)), E(F(3), F(5)), E(F(2), F(4))) == (3, 2, 4, 3))
print("      E(0,d) for d = 1..8:", ", ".join(str(E(F(0), F(d))) for d in range(1, 9)))
ok("E(0,6) = E(0,7) = E(0,8) = 4", {E(F(0), F(d)) for d in (6, 7, 8)} == {4})
ok("at d = 2p the powers p and 2p give the same value",
   all(min(p, d - p / 2) == min(2 * p, d - p) for p in (F(1, 4), F(1), F(8)) for d in (2 * p,)))
# E(0,d) is linear in d between multiples of p/2. So both sides of the balance are piecewise linear in d
# on [p, 2p], with corners only at multiples of p/8. Equality at multiples of p/16 proves it on [p, 2p].
ok("balance at d = 1, 17/16, ..., 2 (with scaling and shifting: for all pairs)",
   all(balanced(E, F(0), 1 + F(i, 16)) for i in range(17)))
R = [(F(random.randint(-9999, 9999), q), F(random.randint(-9999, 9999), q)) for q in (7, 64, 1000, 12345) for _ in range(5000)]
ok("balance, symmetry, strictly between: 20000 random pairs",
   all(balanced(E, x, y) and E(x, y) == E(y, x) and (x == y or min(x, y) < E(x, y) < max(x, y)) for x, y in R))
ok("never decreasing, and slope at most 1", all(0 <= E(x, y + t) - E(x, y) <= t for x, y in R for t in (F(1, 3),)))
ok("four numbers 0,0,1,2: the two orders give 1 and 3/4",
   (E(E(F(0), F(0)), E(F(1), F(2))), E(E(F(0), F(1)), E(F(0), F(2)))) == (1, F(3, 4)))

print("2. The ruler behind it: slope 1 up to the mark 0, slope 1/2 after it")
kink = lambda s: s if s <= 0 else s / 2
ok("E(mark s, mark s+h) = mark s+h/2 for h = 1, 1/2, 1/4",
   all(E(kink(F(i, 24)), kink(F(i, 24) + h)) == kink(F(i, 24) + h / 2) for i in range(-60, 60) for h in (F(1), F(1, 2), F(1, 4))))

print("3. A ruler with doubling and corners: log2 joined by straight lines")


def theta(s):
    k, p = 0, F(1)
    while p > s:
        p, k = p / 2, k - 1
    while 2 * p <= s:
        p, k = 2 * p, k + 1
    return k + s / p - 1


def place(d):
    """a place s with theta(s+1) - theta(s) = d, exactly: the difference is linear between corners"""
    lo, hi = F(1), F(1)
    while theta(lo + 1) - theta(lo) < d:
        lo /= 2
    while theta(hi + 1) - theta(hi) > d:
        hi *= 2
    c = sorted({lo, hi} | {F(2) ** k for k in range(-60, 61) if lo < F(2) ** k < hi} | {F(2) ** k - 1 for k in range(1, 61) if lo < F(2) ** k - 1 < hi})
    for a, b in zip(c, c[1:]):
        u, v = theta(a + 1) - theta(a), theta(b + 1) - theta(b)
        if u >= d >= v:
            return a if u == v else a + (b - a) * (u - d) / (u - v)
    return lo


def T(x, y):
    if x == y:
        return x
    x, y = min(x, y), max(x, y)
    s = place(y - x)
    return x + theta(s + F(1, 2)) - theta(s)


ok("theta(2s) = theta(s) + 1", all(theta(F(2 * i, 37)) == theta(F(i, 37)) + 1 for i in range(1, 300)))
ok("balance for 400 random pairs", all(balanced(T, F(0), F(random.randint(1, 4000), 1000)) for _ in range(400)))

print("4. The smooth example, theta(s) = log s + sin(2 pi log2 s)/100 (floating point)")
K = 2 * pi / log(2)
e = 0.01


def th(s):
    return log(s) + e * sin(K * log(s))


def mean_of(f):
    """the mean of the ruler f: find s with f(s+1) - f(s) = y - x by halving, then go to f(s+1/2)"""
    def mean(x, y):
        if x == y:
            return x
        x, y = min(x, y), max(x, y)
        lo, hi = -80.0, 80.0
        for _ in range(100):
            m = (lo + hi) / 2
            if f(exp(m) + 1) - f(exp(m)) > y - x:
                lo = m
            else:
                hi = m
        return x + f(exp(lo) + 0.5) - f(exp(lo))
    return mean


def defect(M, x, y):
    z = M(x, y)
    return abs(M(M(x, z), M(z, y)) - z)


S = mean_of(th)
print("      K = 2 pi/log 2 = %.6f, largest amplitude 1/(K sqrt(1+K^2)) = %.7f" % (K, 1 / (K * sqrt(1 + K * K))))
low = lambda a: min(1 + a * K * cos(t) + a * K * K * sin(t) for t in (2 * pi * i / 20000 for i in range(20000)))
ok("-s^2 theta'' > 0 for the amplitude 0.01 and 0.01209, not for 0.0122", low(.01) > .17 and low(.01209) > 0 > low(.0122))
gap = max(defect(S, random.uniform(-3, 3), random.uniform(-3, 3)) for _ in range(2000))
ok("balance for 2000 random pairs up to 1e-12", gap < 1e-12)
print("      S(0,1) = %.6f, S(0,3) = %.6f" % (S(0, 1), S(0, 3)))
v = S(S(0, 1), S(2, 4)) - S(S(0, 2), S(1, 4))
print("      four numbers 0,1,2,4: difference of the two orders %.5f" % v)
ok("this difference is not 0", abs(v - 0.00232) < 1e-5)
c = lambda t: (1 + e * K * cos(t) + e * K * K * sin(t)) / (8 * (1 + e * K * cos(t)) ** 2)
w = [c(2 * pi * i / 20000) for i in range(20000)]
print("      (S(0,d) - d/2)/d^2 swings between %.4f and %.4f as d tends to 0" % (min(w), max(w)))
worst = 0
for i in range(16):
    s = 2 ** (9 + i / 16)
    d = th(s + 1) - th(s)
    worst = max(worst, abs((th(s + .5) - th(s) - d / 2) / d ** 2 - c(K * log(s))))
ok("the formula for the swing agrees at 16 places near s = 512 up to 0.01", worst < .01)

print("5. Planted errors must be found")
ok("p/3 in place of p/2 breaks the balance", not all(balanced(lambda x, y: E(x, y, 3), F(0), 1 + F(i, 16)) for i in range(17)))
ok("the ruler with slopes 1 and 1/3 does not belong to E",
   any(E(k3(F(i, 24)), k3(F(i, 24) + 1)) != k3(F(i, 24) + F(1, 2)) for k3 in (lambda s: s if s <= 0 else s / 3,) for i in range(-60, 60)))
ok("the ruler log s + sin(3 log s)/20, without doubling, breaks the balance",
   defect(mean_of(lambda s: log(s) + sin(3 * log(s)) / 20), 0, 1) > 1e-6)
print("ALL CHECKS PASS")

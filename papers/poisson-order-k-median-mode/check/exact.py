"""Checks in exact arithmetic (fractions, or integers in units of 2^-320). They are not a part of the proof.
   exact.py          the example of the README, the counterexample, both formulas on samples, the double modes, the 1/n terms, and a scan
   exact.py full     a longer scan for further counterexamples to the side conjecture (k = 2..20)"""
import random
import sys
from fractions import Fraction as Fr
from mpmath import mp, mpf

mp.dps = 40
ONE = 1 << 320


def require(condition, what):
    if not condition:
        raise SystemExit(f"FAILURE: {what}")


def exact(k, lam, J):
    "h_j = p_j/p_0, j = 0..J, as fractions, directly from the recursion"
    h = [Fr(1)]
    for j in range(1, J + 1):
        h.append(lam * sum(i * h[j - i] for i in range(1, min(k, j) + 1)) / j)
    return h


def big(k, lam, J):
    "the same in units of 2^-320, rounded down, with sliding sums that are exact for integers"
    a, b, h = lam.numerator, lam.denominator, [ONE]
    S = T = ONE
    for j in range(1, J + 1):
        x = a * S // (b * j)
        h.append(x)
        old = h[j - k] if j >= k else 0
        S += x + T - (k + 1) * old
        T += x - old
    return h


def modes(h):
    M = max(h)
    return [i for i, x in enumerate(h) if x == M]


def half(k, lam):
    return mp.exp(mpf(k * lam.numerator) / lam.denominator) / 2


def median(k, lam, h, unit=1):
    s, goal = 0, half(k, lam)
    for i, x in enumerate(h):
        s += x
        if mpf(Fr(s).numerator) / Fr(s).denominator / unit >= goal:
            return i


kappa = lambda k: k * (k + 1) // 2
DM = lambda k: (k + 4) // 8
MM = lambda k: (3 * k + 5) // 8

print("== example: groups of 1 to 4, two of each size on average")
h = exact(4, Fr(2), 60)
print("   chance of 17, 18, 19, 20, 21 customers in percent:", *(f"{float(mpf(h[j].numerator) / h[j].denominator * 100 * mp.exp(-8)):.3f}" for j in range(17, 22)))
s18, s19 = (float(sum(mpf(x.numerator) / x.denominator for x in h[:m + 1]) * 100 * mp.exp(-8)) for m in (18, 19))
print(f"   at most 18: {s18:.2f} percent, at most 19: {s19:.2f} percent; mode {modes(h)}, median {median(4, Fr(2), h)}, mean 20")
require(modes(h) == [18] and median(4, Fr(2), h) == 19, "example")

print("== counterexample: k = 2, lambda = 4/3, mean 4")
h = exact(2, Fr(4, 3), 12)
print("   h_0..h_6 =", *h[:7])
require(modes(h) == [2] and max(h[5:]) < h[2], "counterexample")
lam = mp.findroot(lambda x: x ** 3 + 12 * x ** 2 - 24, 1.34)
print(f"   h_2 = h_4 at lambda = {mp.nstr(lam, 12)}, mean {mp.nstr(3 * lam, 12)}")
for lam in (Fr(4, 3), Fr(134, 100), Fr(1341, 1000), Fr(1342, 1000)):
    print(f"   lambda = {lam}: mode {modes(exact(2, lam, 12))}, floor(3 lambda) - 2 = {int(3 * lam) - 2}")

print("== both formulas in fractions: k = 2..7, kappa <= n < 6 kappa")
count = 0
for k in range(2, 8):
    for n in range(kappa(k), 6 * kappa(k)):
        h, lam = exact(k, Fr(n, kappa(k)), n), Fr(n, kappa(k))
        require(median(k, lam, h) == n - DM(k), ("median", k, n))
        require(n < 2 * kappa(k) or modes(h) == [n - MM(k)], ("mode", k, n))
        count += 1
print(f"   {count} pairs (k, n), all agree")

print("== the same with integers: first and last mean of the finite part, and a random one")
random.seed(23)
count = 0
for k in [*range(2, 60, 3), 59, 75, 101, 130, 163, 199]:
    for lo, num in ((kappa(k), 9), (2 * kappa(k), 32)):
        for n in (lo, lo + num * (k + 1), random.randint(lo, lo + num * (k + 1))):
            lam = Fr(n, kappa(k))
            h = big(k, lam, n)
            require(median(k, lam, h, ONE) == n - DM(k), ("median", k, n))
            require(lo == kappa(k) or modes(h) == [n - MM(k)], ("mode", k, n))
            count += 1
print(f"   {count} pairs, all agree")

print("== below the stated range: all n from kappa to 2 kappa - 1 where the mode formula fails, k = 2..15")
fails = [(k, n) for k in range(2, 16) for n in range(kappa(k), 2 * kappa(k)) if modes(big(k, Fr(n, kappa(k)), n)) != [n - MM(k)]]
print("  ", *fails)
require(fails == [(2, 4), (3, 8), (4, 11), (6, 21)], "exceptions")

print("== Theorem 2: 41 means from n to n+1, 60 random pairs")
for _ in range(60):
    k = random.randint(2, 45)
    n = random.randint(2 * kappa(k), 2 * kappa(k) + 40 * (k + 1))
    m, path = n - MM(k), []
    for a in range(41):
        path.append(modes(big(k, Fr(40 * n + a, 40 * kappa(k)), n + 1)))
    require(all(x in ([m], [m + 1], [m, m + 1]) for x in path) and path == sorted(path) and path[0] == [m] and path[-1] == [m + 1], ("Theorem 2", k, n))
print("   the mode moves once from m to m+1")

print("== Theorem 4: n (alpha - n - limit) and n (beta - n - limit) against the exact coefficients")


def root(f, n):
    a, b = Fr(n), Fr(n + 1)
    sign = f(a) > 0
    require((f(b) > 0) != sign, "no change of sign")
    for _ in range(50):
        c = (a + b) / 2
        a, b = (c, b) if (f(c) > 0) == sign else (a, c)
    return a


for k in (2, 3, 5, 8):
    K, q, n = 2 * k + 1, kappa(k), 40 * kappa(k)
    la, lb = Fr((k + 4) % 8, 8) + Fr(k, 8 * K), Fr((3 * k + 5) % 8, 8) + Fr(k - 1, 8 * K)
    ca, cb = Fr(q * (11 * q * q + 20 * q + 1), 20 * (8 * q + 1) ** 2), Fr(3 * q * (q - 1) * (5 * q + 1), 4 * (8 * q + 1) ** 2)
    alpha = root(lambda mu: mpf(sum(big(k, mu / q, n - DM(k)))) / ONE - half(k, mu / q), n)

    def step(mu):
        h = big(k, mu / q, n - MM(k) + 1)
        return h[-1] - h[-2]
    beta = root(step, n)
    print(f"   k = {k}, n = {n}: {float((alpha - n - la) * n):.5f} and {float(ca):.5f}; {float((beta - n - lb) * n):.5f} and {float(cb):.5f}")

last = 20 if sys.argv[1:] == ["full"] else 8
print(f"== scan of the side conjecture: k = 2..{last}, all means that are multiples of 1/40, lambda <= 2")
for k in range(2, last + 1):
    bad = []
    for a in range(40 * k, 80 * kappa(k) + 1):
        J = a // 40
        ms = modes(big(k, Fr(a, 40 * kappa(k)), J))
        require(ms[0] == 0 or ms[0] >= J - k, ("weak bound", k, a))
        if 0 < ms[0] <= J - k:
            bad.append(Fr(a, 40))
    if bad:
        print(f"   k = {k}: the strict bound fails for the means", *bad)
print("   all failures of the strict bound are listed above; the weak bound never fails")

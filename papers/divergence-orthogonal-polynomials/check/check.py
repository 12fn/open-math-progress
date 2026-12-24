"""Tests for the paper. Tests, not proofs. Python 3.9 or later, standard library only.
Exact arithmetic (Fraction) wherever a line says "exact". Planted errors must be caught."""
import os
import random
import sys
from fractions import Fraction as F
from math import comb, erf, exp, factorial, gamma, lgamma, log, pi, sqrt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gammalaw import gamma_moments

random.seed(20261224)
bad = []


def report(ok, text):
    print(("ok    " if ok else "WRONG ") + text)
    if not ok:
        bad.append(text)


def planted(caught, text):
    print(("ok    planted error caught: " if caught else "WRONG planted error NOT caught: ") + text)
    if not caught:
        bad.append(text)


def divergence(P, Q):
    return sum(p * log(p / q) for p, q in zip(P, Q) if p > 0)


# ---------------------------------------------------------------- binomial laws
def binomial(n, p):
    """the weights, the numbers N K(x) from the definition (3) of the paper, and N^2 = n(n-1)/2; all exact"""
    q = 1 - p
    w = [comb(n, x) * p**x * q**(n - x) for x in range(n + 1)]
    NK = [((x - n * p)**2 - (1 - 2 * p) * (x - n * p) - n * p * q) / (2 * p * q) for x in range(n + 1)]
    return w, NK, F(n * (n - 1), 2)


def binomial_exact(limit_l2, only_x=1):
    """conditions of the lemma for the binomial law; returns numbers of pairs, of pairs with l > 1, largest l E|K|"""
    pairs = big = 0
    top = F(0)
    for n in range(2, 41):
        for i in range(1, 20):
            p = F(i, 20)
            for p in (p, p / n):
                w, NK, N2 = binomial(n, p)
                h = p / (1 - p)
                for x in range(n + 1):
                    y = n - x
                    if NK[x] != x * (x - 1) / (2 * h) - x * y + y * (y - 1) * h / 2:
                        return None
                if sum(w) != 1 or sum(a * b for a, b in zip(w, NK)) != 0 or sum(a * b * b for a, b in zip(w, NK)) != N2:
                    return None
                l2 = min(NK)**2 / N2
                lEK = -min(NK) * sum(a * abs(b) for a, b in zip(w, NK)) / N2
                if l2 > limit_l2 or lEK > 1:
                    return None
                pairs += 1
                if l2 > 1:
                    big += 1
                    at = only_x if p <= F(1, 2) else n - only_x
                    if [x for x in range(n + 1) if NK[x] < 0] != [at]:
                        return None
                top = max(top, lEK)
    return pairs, big, top


r = binomial_exact(2)
report(r is not None and r[1] > 50, f"binomial, exact: moments, formula (7), l^2 <= 2, l E|K| <= 1, one negative value if l > 1 ({r[0]} pairs (n,p), {r[1]} with l > 1, largest l E|K| = {r[2]})")
planted(binomial_exact(F(3, 2)) is None, "l^2 <= 3/2 for binomial laws")
planted(binomial_exact(2, 2) is None, "the negative value is at x = 2")


def binomial_bound(constant, sign, trials=6000):
    """least value of D - constant*mu^2 over random and over tilted laws with sign*mu <= 0"""
    least = 1.0
    for _ in range(trials):
        n = random.randint(2, 40)
        p = random.random()**random.choice((1, 3))
        p = min(max(p, 1e-3), 1 - 1e-3)
        w, NK, N2 = binomial(n, p)
        K = [k / sqrt(N2) for k in NK]
        if random.random() < 0.5:
            t = random.uniform(0, 6) * sign
            top = max(-t * k for k in K)
            P = [a * exp(-t * k - top) for a, k in zip(w, K)]
        else:
            P = [random.random()**8 * a**random.random() for a in w]
        S = sum(P)
        P = [a / S for a in P]
        mu = sum(a * k for a, k in zip(P, K))
        if sign * mu <= 0:
            least = min(least, divergence(P, w) - constant * mu * mu)
    return least


report(binomial_bound(0.5, 1) > -1e-10, "binomial: D >= mu^2/2 for 6000 random or tilted laws P")
planted(binomial_bound(0.51, 1) < -1e-6, "the constant 0.51 in place of 1/2")
planted(binomial_bound(0.5, -1) < -1e-3, "the bound for positive moments")

# worked example of the README: a fair coin tossed n = 10 times, always 5 heads
w, NK, N2 = binomial(10, F(1, 2))
D5 = -log(w[5])
b5 = float(NK[5]**2 / N2 / 2)
report(abs(D5 - 1.4020) < 1e-4 and abs(b5 - 5 / 18) < 1e-12, f"10 tosses, always 5 heads: D = {D5:.4f}, bound {b5:.4f}")
P = [F(0)] * 11
P[4], P[5], P[6] = F(1, 4), F(1, 2), F(1, 4)
D3 = divergence([float(a) for a in P], [float(a) for a in w])
mu2 = sum(a * b for a, b in zip(P, NK))**2 / N2
report(abs(D3 - 0.4535) < 1e-4 and mu2 / 2 == F(8, 45), f"10 tosses, 4, 5, 6 heads with probabilities 1/4, 1/2, 1/4: D = {D3:.4f}, bound {float(mu2 / 2):.4f}")

# ---------------------------------------------------------------- the lemma, the criterion
def lemma_laws(l2max, crit_only):
    """random finite laws; violations of E exp(-tK) <= 1 + (cosh lt - 1)/l^2 <= exp(t^2/2)"""
    used = wrong = 0
    for _ in range(20000):
        m = random.randint(2, 7)
        z = [random.gauss(0, 1) * random.choice((1, 1, 3)) for _ in range(m)]
        w = [random.random()**random.choice((1, 4)) + 1e-9 for _ in range(m)]
        S = sum(w); w = [a / S for a in w]
        mean = sum(a * b for a, b in zip(w, z)); sd = sqrt(sum(a * (b - mean)**2 for a, b in zip(w, z)))
        if sd < 1e-6:
            continue
        z = [(b - mean) / sd for b in z]
        g = sum(a * b**3 for a, b in zip(w, z)); k4 = sum(a * b**4 for a, b in zip(w, z))
        if k4 - 1 - g * g < 1e-6:
            continue
        K = [(b * b - g * b - 1) / sqrt(k4 - 1 - g * g) for b in z]
        l = -min(K); lE = l * sum(a * abs(b) for a, b in zip(w, K))
        crit = k4 >= 2 + 1.5 * g * g + g**4 / 16
        if crit and l > 1 + 1e-9:
            wrong += 1
        if crit if crit_only else (l * l <= l2max and lE <= 1):
            used += 1
            for t in (0.1, 0.5, 1, 2, 4):
                E = sum(a * exp(-t * b) for a, b in zip(w, K))
                mid = 1 + (exp(l * t) + exp(-l * t) - 2) / 2 / (l * l)
                if E > mid * (1 + 1e-9) or mid > exp(t * t / 2) * (1 + 1e-9):
                    wrong += 1
    return used, wrong


u, v = lemma_laws(3, False)
report(v == 0 and u > 1000, f"lemma: {u} random laws with l^2 <= 3 and l E|K| <= 1")
u, v = lemma_laws(3, True)
report(v == 0 and u > 300, f"skewness and kurtosis criterion: {u} random laws")


def three_points(l2, t):
    """K = l, 0, -l with probabilities 1/(2l^2), 1 - 1/l^2, 1/(2l^2)"""
    l = sqrt(l2)
    return 1 + (exp(l * t) + exp(-l * t) - 2) / 2 / l2 <= exp(t * t / 2)


report(all(three_points(3, i / 20) for i in range(1, 200)), "three-point law with l^2 = 3: the bound holds")
planted(not all(three_points(3.2, i / 20) for i in range(1, 200)), "l^2 <= 3.2 in place of l^2 <= 3")

# ---------------------------------------------------------------- Poisson laws, order k
def charlier2(k, x, lam):
    """square of the normalised Charlier polynomial of order k, exact, and its sign"""
    S = F(0)
    for i in range(k + 1):
        fall = 1
        for j in range(i):
            fall *= x - j
        S += comb(k, i) * (-lam)**(k - i) * fall
    return S * S / (lam**k * factorial(k)), S


def constant_law(k, lam):
    """X = k-1: is the claimed bound of order k larger than D(X||Po(lam)) = lam - (k-1) log lam + log (k-1)! ?"""
    c2, S = charlier2(k, k - 1, lam)
    D = float(lam) + (k - 1) * log(1 / lam) + log(factorial(k - 1))
    return S < 0 and float(c2) / 2 > D, D, float(c2) / 2


ok = all(constant_law(k, F(1, k * k) / d)[0] for k in range(3, 31) for d in (1, 2, 10, 1000))
_, D, B = constant_law(3, F(1, 10))
report(ok and abs(D - 5.3983) < 1e-4 and abs(B - 24.3901) < 1e-4, f"Poisson, order k = 3..30, X = k-1, lambda <= 1/k^2: the bound of order k fails; k = 3, lambda = 1/10: D = {D:.4f}, bound {B:.4f}")
planted(not constant_law(2, F(1, 4))[0], "the same example for k = 2 (there the bound is true)")


def poisson2(lam, t):
    N = sqrt(2) * lam
    w = exp(-lam); E = 0.0
    for x in range(400):
        E += w * exp(-t * (x * (x - 1) - 2 * lam * x + lam * lam) / N)
        w *= lam / (x + 1)
    return E - exp(t * t / 2)


report(all(poisson2(a / 10, b / 4) <= 1e-9 * exp(b * b / 32) for a in range(1, 60) for b in range(1, 40)), "Poisson, order 2: E exp(-tC) <= exp(t^2/2) on a grid")

# ---------------------------------------------------------------- Gamma laws
def J(s):
    u = sqrt(1 + s); r, q = u * (u + 1), u * (u - 1)
    return u * (r**s * exp(-r) + q**s * exp(-q)) / gamma(1 + s)


def J_direct(s, n=200000):
    """l E|K| = 2 l E K^- by the midpoint rule on the interval where K < 0"""
    u = sqrt(1 + s); r, q = u * (u + 1), u * (u - 1); d = (r - q) / n; S = 0.0
    for i in range(n):
        x = q + (i + 0.5) * d
        S -= (x * x - 2 * (s + 1) * x + s * (s + 1)) * x**(s - 1) * exp(-x)
    return 2 * S * d / gamma(s) / (2 * s)


report(all(abs(J(s) - J_direct(s)) < 1e-6 for s in (0.1, 0.2, 0.5, 1, 3)), "Gamma: closed formula for l E|K|")
rows = [(1 / 5, 1 / 3, 0.94), (1 / 3, 3 / 5, 0.92), (3 / 5, 1, 0.91)]
report(all(J(a + (b - a) * i / 400) < c for a, b, c in rows for i in range(401)), "Gamma: l E|K| below 0.94, 0.92, 0.91 in the three rows of the table")


def table(a, b, gmin):
    u = sqrt(1 + b); ra = 1 + a + sqrt(1 + a)
    return u * (ra**b * exp(-ra) + a**a * exp(-a)) / gmin


report(table(1/5, 1/3, .8929) < .94 and table(1/3, 3/5, .8856) < .92 and table(3/5, 1, .8856) < .91, "Gamma: the three estimates of the table")


def gamma_ok(s):
    return all(log(gamma_moments(s, t / 5)[0]) <= t * t / 50 + 1e-7 for t in range(1, 26))


report(all(gamma_ok(s) for s in (0.067, 0.08, 0.1, 0.2, 0.5, 1, 2)), "Gamma: the bound on a grid for s = 0.067 ... 2")
planted(not gamma_ok(0.066), "the bound for Gamma laws with alpha = -0.934")


def G(s):
    return 1/(4*s) + 1/4 - (s+1) - (1-s)*log(1+s) + log(2*pi)/2 + 1.5*log(s) + log(erf((s+1)/sqrt(2*s)))


report(0.0006 < G(0.06) < 0.0008 and all(G(i / 1000) > G((i + 1) / 1000) for i in range(2, 60)), f"Gamma: G(0.06) = {G(0.06):.6f} > 0 and G decreases")
k, D = 0.4812, 0
kap = (1 - k) / k; l2 = 1.067 / 0.134; y = 0.34
report((k - (1 - k) * kap) / 6 + y * ((k * exp(y) + (1 - k) * kap**2) / 24 - 1 / (8 * l2)) < 0, "Gamma: the estimate for g(s+1) <= 0.34")

# ---------------------------------------------------------------- negative binomial laws
def nb(r, th):
    """K and weights up to a small tail"""
    N = sqrt(r * (r + 1) / 2); w = (1 - th)**r; x = 0; out = []
    while x < 40 + 3 * r * th / (1 - th) or w * x**4 > 1e-10:
        out.append(((x*(x-1)/(2*th) - x*(r+x) + (r+x)*(r+x+1)*th/2) / N, w)); w *= (r + x) * th / (x + 1); x += 1
    return out


def nb_check(rs):
    top = 0
    for r in rs:
        for i in range(1, 96):
            L = nb(r, i / 100)
            if abs(sum(k * w for k, w in L)) > 1e-6 or abs(sum(k * k * w for k, w in L) - 1) > 1e-6:
                return None
            l = -min(k for k, _ in L); e = l * sum(abs(k) * w for k, w in L)
            if l * l > 3 + 1e-9 or e > 1 or min(k for k, _ in L[2:]) <= -1:
                return None
            top = max(top, e)
    return top


r = nb_check((2, 2.1, 2.5, 3, 5, 10, 40))
report(r is not None, f"negative binomial, r >= 2: moments, l^2 <= 3, l E|K| <= 1 on a grid, largest {r or 0:.3f}")
planted(nb_check((1,)) is None, "the same conditions for r = 1")


def nb_point(r, th):
    """X = 1: D < K(1)^2/2 ?"""
    D = -log(r * th * (1 - th)**r); B = (r + 1) / r * (1 - (r + 2) * th / 2)**2
    return D < B, D, B


ok, D, B = nb_point(0.25, 0.05)
report(ok and all(nb_point(1 / (4 + i / 10), 0.05)[0] for i in range(2000)), f"negative binomial, X = 1, theta = 1/20, r <= 1/4: the bound fails; r = 1/4: D = {D:.4f}, bound {B:.4f}")

print("ALL TESTS PASS" if not bad else "TESTS FAILED: %d" % len(bad))
raise SystemExit(1 if bad else 0)

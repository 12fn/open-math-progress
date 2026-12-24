"""Checks for PROOF.md: zeros of Taylor sections and of Lagrange interpolants. Standard Python, no packages.
Run: python3 check.py
Section 1 is exact (fractions, with a bound for everything left out). Sections 2 and 3 are tests with rounded numbers."""
import cmath
import math
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import factorial

getcontext().prec = 170


def ev(c, z):
    r = 0 * z
    for a in reversed(c):
        r = r * z + a
    return r


def diff(c):
    return [j * a for j, a in enumerate(c)][1:]


def block(T, n, w, d):
    """p, q such that T(z) + p z^(n-1) + q z^n vanishes at w and at w + d (formula (3) of PROOF.md); d = 0: double zero at w"""
    if d:
        u, v = -ev(T, w) / w**(n - 1), -ev(T, w + d) / (w + d)**(n - 1)
        q = (v - u) / d
        return u - q * w, q
    t, s = ev(T, w), ev(diff(T), w) if len(T) > 1 else 0 * w
    return (w * s - n * t) / w**(n - 1), ((n - 1) * t - w * s) / w**n


def spread(c, w, r):
    """|c(w)|, and sum over k >= 1 of |c^(k)(w)| r^k / k!; so |c(z) - c(w)| is at most the second number for |z - w| <= r"""
    first, total, k = abs(ev(c, w)), 0, 0
    while len(c) > 1:
        c, k = diff(c), k + 1
        c = [x / k for x in c]                               # now c = (k-th derivative)/k!
        total += abs(ev(c, w)) * r**k
    return first, total


def ratio(S, P, w, r, rest=0):
    """A lower bound for |P/S| on the disc |z - w| <= r from the Taylor expansions at w; 'rest' bounds what is missing in P"""
    (p0, p1), (s0, s1) = spread(P, w, r), spread(S, w, r)
    return (p0 - p1 - rest) / (s0 + s1)


# ---------- 1. one block, exact ----------
def one_block(n, w, d, K=4):
    """f = exp(p z^(n-1) + q z^n), sigma = 1. Taylor coefficients: a_m = p^(s-t) q^t / ((s-t)! t!) for m = s(n-1) + t."""
    p, q = block([F(1)], n, w, d)
    N, M = n + 1, (K + 1) * (n + 1)
    a = [F(0)] * M
    for s in range(M // (n - 1) + 1):
        for t in range(s + 1):
            if s * (n - 1) + t < M:
                a[s * (n - 1) + t] += p**(s - t) * q**t / (factorial(s - t) * factorial(t))
    S, P = a[:N], [sum(a[j + k * N] for k in range(1, K + 1)) for j in range(N)]
    A, s0 = abs(p) + abs(q), M // n
    assert A < 1 and M >= n * s0
    rest = (w + 2 * d)**n * 2 * A**s0 / factorial(s0)     # all a_m with m >= M belong to powers s >= s0
    return S, P, rest


print("1. one block, sigma = 1: S_n has the zeros w and w + d. Exact lower bound for |P_n/S_n| on the discs of radius d/2")
print("   round w and w + d, and the value of P_n(w) (w/sigma)^(n+1), which tends to 1/2")
for n, w, d in ((12, F(17, 10), F(1, 1000)), (12, F(17, 10), F(1, 10**6)), (24, F(9, 5), F(1, 10**5)), (40, F(19, 10), F(1, 10**8))):
    S, P, rest = one_block(n, w, d)
    assert ev(S, w) == 0 == ev(S, w + d)
    b = min(ratio(S, P, w, d / 2, rest), ratio(S, P, w + d, d / 2, rest))
    assert b > 1
    print(f"   n = {n}, w = {float(w)}, d = {float(d):.0e}: |P_n/S_n| > {math.floor(b)}, scaled value {float(ev(P, w) * w**(n + 1)):.6f}")

S, P, rest = one_block(12, F(17, 10), F(1, 1000))
print("   the example of the README: S_12 = 1 + p z^11 + q z^12, p = %.10e, q = %.10e" % (S[11], S[12]))


# ---------- 2. two blocks ----------
def series(g, M):
    """Taylor coefficients of exp(g) up to z^M, g = {exponent: coefficient}, by m a_m = sum k g_k a_(m-k)"""
    a = [D(1)]
    for m in range(1, M + 1):
        a.append(sum((k * c * a[m - k] for k, c in g.items() if k <= m), D(0)) / m)
    return a


def section_and_P(g, n, K=6):
    a = series(g, (K + 1) * (n + 1) - 1)
    return a[:n + 1], [sum(a[j + k * (n + 1)] for k in range(1, K + 1)) for j in range(n + 1)]


print("2. two blocks, sigma = 1 (test with 170 digits): n = 5, w = 1.5, d = 0.01 and n = 250, w = 1.6, d = 1e-40")
print("   (the limit is for large n; n = 5 is far from it)")
g = {}
for n, w, d in ((5, D("1.5"), D("0.01")), (250, D("1.6"), D("1e-40"))):
    E = sum((c * w**k for k, c in g.items()), D(0)).exp()
    T = series(g, n)
    p0, q0 = block(T, n, w, D(0))
    S, P = section_and_P({**g, n - 1: p0, n: q0}, n)
    print(f"   n = {n}, d = 0: E = {E:.8f}, scaled P_n(w) = {ev(P, w) * w**(n + 1):.8f}, predicted limit E(2-E)/2 = {E * (2 - E) / 2:.8f}")
    p, q = block(T, n, w, d)
    if g:
        print(f"      the second block is at most {abs(p) * D('1.5')**(n - 1) + abs(q) * D('1.5')**n:.1e} for |z| <= 1.5")
    g = {**g, n - 1: p, n: q}
for n, w, d in ((5, D("1.5"), D("0.01")), (250, D("1.6"), D("1e-40"))):
    S, P = section_and_P(g, n, 60 if n == 5 else 6)
    b = min(ratio(S, P, w, d / 2), ratio(S, P, w + d, d / 2))
    assert b > 1
    print(f"   both blocks together, n = {n}: |P_n/S_n| > {b:.1e} on both discs")


# ---------- 3. the zeros of L_n ----------
def zeros(c):
    """all zeros of a polynomial with complex coefficients (method of Aberth), scaled by 2"""
    c = [x * 2.0**j for j, x in enumerate(c)]
    n, dc = len(c) - 1, diff(c)
    z = [cmath.rect(0.97 + 0.05 * (k % 2), 2 * math.pi * (k + 0.3) / n) for k in range(n)]
    for _ in range(400):
        move = 0
        for i in range(n):
            f, h = ev(c, z[i]), ev(dc, z[i])
            if f == 0:
                continue
            s = sum(1 / (z[i] - z[j]) for j in range(n) if j != i)
            step = 1 / (h / f - s)
            z[i] -= step
            move = max(move, abs(step))
        if move < 1e-13:
            break
    return [2 * x for x in z]


print("3. f(z) = 1/(2-z) + exp(z)/(2+iz)^2, rho = 2, sigma = 1.5 (rounded numbers): zeros of L_n and the uniform measure")
print("   n, part of the zeros with 1.8 < |z| < 2.2, largest error of a zero count in an arc from angle 0, as a part of n")


def taylor(M):
    a = []
    ex = [1 / factorial(j) for j in range(M + 1)]
    r = [(j + 1) * (-0.5j)**j / 4 for j in range(M + 1)]
    for m in range(M + 1):
        a.append(0.5**(m + 1) + sum(ex[j] * r[m - j] for j in range(min(m, 60) + 1)))
    return a


for n in (20, 40, 80):
    N, K = n + 1, 10
    a = taylor(K * N + n)
    L = [sum(a[j + k * N] * 1.5**(k * N) for k in range(K + 1)) for j in range(N)]
    z = zeros(L)
    t = sorted(cmath.phase(x) % (2 * math.pi) / (2 * math.pi) for x in z)
    err = max(max(abs((i + 1) / n - x), abs(i / n - x)) for i, x in enumerate(t))
    near = sum(1.8 < abs(x) < 2.2 for x in z) / n
    print(f"   {n:3d} {near:.2f} {err:.3f}")

# ---------- 4. the last sentence of the conjecture ----------
c, total, k = {0: F(1), 1: F(1), 2: F(-1, 25)}, F(2, 25), 1            # F(y) of PROOF.md, Section 5
while k < 30:
    assert total < 1 and sum(c.values()) - 2 < 0 < sum(a * F(-9, 10)**j for j, a in c.items())   # F_m(-1) < 0 < F_m(-9/10)
    k += 1
    c[2 * k * k] = F(2, 25 * 2**k)
    total += 2 * k * k * c[2 * k * k]
print("4. F(y) = 1 + y - y^2/25 + ...: the first 29 different sections of degree >= 2 have one zero between -1 and -0.9")

# ---------- 5. planted errors ----------
bad = 0
S, P, rest = one_block(12, F(17, 10), F(1, 10))                    # d far too large
bad += ratio(S, P, F(17, 10), F(1, 20), rest) <= 1
S, P, rest = one_block(12, F(17, 10), F(1, 1000))
S[12] += F(1, 10**4)                                               # a wrong coefficient: w is not a zero
bad += ratio(S, P, F(17, 10), F(1, 2000), rest) <= 1
S = [F(1)] + [F(0)] * 11 + [-1 / F(17, 10)**12]                    # one simple zero near w, as for the functions of the paper
S2, P2, rest = one_block(12, F(17, 10), F(1, 1000))
bad += ratio(S, P2, F(17, 10), F(1, 10), rest) <= 1
assert bad == 3
print("5. 3 planted errors are caught")
print("ALL TESTS PASS")

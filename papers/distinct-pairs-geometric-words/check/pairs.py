"""Exact quantities for words Z_1 ... Z_n of independent letters with P(Z = i) = p q^(i-1), q = 1-p. Standard library only.

The probability that a word of length n avoids a set of pairs is the coefficient of z^n in 1/(1 - z + g(z)), where
g is the generating function of the clusters with changed sign (paper, Section 6; common letters: source, Section 5). For two pairs the largest part is
-residue at the smallest zero z0; the others are far below the rounding error for n >= 100 (tested in check.py)."""
from math import exp, expm1, log, log1p


def log_avoid(n, g, dg):
    """ln of the probability, from the smallest zero z0 = 1 + d of 1 - z + g(z), found with Newton's method"""
    d = 0.0
    for _ in range(100):
        step = (g(1 + d) - d) / (1 - dg(1 + d))
        d += step
        if abs(step) <= 1e-16 * abs(d):
            break
    return -(n + 1) * log1p(d) - log1p(-dg(1 + d))


def one(n, w):                 # one pair (i,j), i != j, w = P_i P_j; also two pairs without overlap, w = sum of both
    return log_avoid(n, lambda z: w * z * z, lambda z: 2 * w * z)


def chain(n, w, t):            # pairs (i,j), (j,l) with i, j, l distinct: w = P_i P_j + P_j P_l, t = P_i P_j P_l
    return log_avoid(n, lambda z: w * z * z - t * z ** 3, lambda z: 2 * w * z - 3 * t * z * z)


def reverse(n, w, s):          # pairs (i,j), (j,i): w = P_i P_j, s = P_i + P_j
    def g(z): return (2 * w * z * z - w * s * z ** 3) / (1 - w * z * z)
    def dg(z): return (4 * w * z - 3 * w * s * z * z) / (1 - w * z * z) + 2 * w * z * g(z) / (1 - w * z * z)
    return log_avoid(n, g, dg)


def moments(p, n, small=1e-9, large=42.0, e=0.0):
    """mean and variance of X_3, the number of distinct pairs of different neighbours. The pairs are grouped by the
    level u = i+j. For the variance, levels with n P_i P_j > large or < small are left out."""
    q = 1 - p
    P = [0.0]
    while len(P) < 3 or P[-1] * P[1] * n > small / q:
        P.append(p * q ** (len(P) - 1))
    U = len(P)                                   # levels 3, ..., U
    P += [p * q ** (k - 1) for k in range(U, 2 * U)]
    c = lambda u: u - 1 - (u % 2 == 0)           # number of pairs i != j with i+j = u
    w = lambda u: p * p * q ** (u - 2)
    L1 = {u: one(n, w(u)) for u in range(3, U + 1)}
    mean = sum(-c(u) * expm1(L1[u]) for u in L1)
    k = U + 1                                    # the rest of the mean, where 1 - (1-w)^(n-1) = (n-1) w
    while c(k) * n * w(k) > 1e-12:
        mean += c(k) * (n - 1) * w(k)
        k += 1
    lev = [u for u in L1 if n * w(u) < large]
    var = sum(-c(u) * exp(L1[u]) * expm1(L1[u]) for u in lev)
    cov = lambda l12, a, b: exp(L1[a] + L1[b]) * expm1(l12 - L1[a] - L1[b])
    for a in lev:
        for b in lev:
            if b < a:
                continue
            f = 1 if a == b else 2               # (a,b) and (b,a)
            count = c(a) * c(b)
            if a == b:
                count -= 2 * c(a)                # the pair itself and the reversed pair
                var += sum(cov(reverse(n, w(a), P[i] + P[a - i]), a, a) for i in range(1, a) if 2 * i != a)
            else:
                for j in range(1, a):            # (i,j), (j,l) with i+j = a, j+l = b
                    i, l = a - j, b - j
                    if i != j and l != j:
                        count -= 2
                        var += 2 * f * (1 + e) * cov(chain(n, w(a) + w(b), P[i] * P[j] * P[l]), a, b)
            if count:                            # no overlap: only w(a) + w(b) matters
                var += f * count * cov(one(n, w(a) + w(b)), a, b)
    return mean, var


def periodic(p, x):
    """sum over all integers k of h(x q^k), h(a) = e^-a - e^-2a; the leading term of Var X_3 is this times ln(n)/L, x = n p^2"""
    L = -log(1 - p)
    k0 = round(log(x) / L)
    return sum(exp(-a) - exp(-2 * a) for a in (exp(log(x) - k * L) for k in range(k0 - int(7 / L) - 3, k0 + int(40 / L) + 3)))

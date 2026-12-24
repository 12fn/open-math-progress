"""Not a part of the proof. Tests of Lemmas 4 to 7 and of Proposition 8 against exact values, in double precision, for n = 24, 60, 76, 110.
Also a comparison of D/y^(3n-6) with the leading form 4 - 40u + (24n-36)u^2, u = p/2. By the referee of the notes, shortened."""
import math
from math import exp, lgamma, log

import numpy as np


class Exact:
    """percolation on K_n, y = exp(-x/n): all quantities of the lemmas for the size limit M"""

    def __init__(self, n, x):
        self.n, self.x, self.y = n, x, exp(-x / n)
        ly = -x / n
        lg = np.array([lgamma(i + 1) for i in range(n + 2)])
        d = np.zeros(n + 1)
        d[1] = 1
        for k in range(2, n + 1):
            j = np.arange(1, k)
            d[k] = np.sum(np.exp(lg[k - 2] - lg[j - 1] - lg[k - 1 - j] + j * (k - j - 1) * ly) * d[j] * d[k - j] * (-np.expm1(j * ly)))
        self.P = {}                        # P[m][k-1] = P(K = k) on m vertices
        for m in range(1, n + 1):
            k = np.arange(1, m + 1)
            self.P[m] = np.exp(lg[m - 1] - lg[k - 1] - lg[m - k] + k * (m - k) * ly) * d[1:m + 1]
        self.f = {m: self.apart(m, m - 1).sum() for m in range(2, n + 1)}
        k = np.arange(1, n - 1)
        self.two = self.P[n][:n - 2] * (n - k) * (n - k - 1) / ((n - 1) * (n - 2))
        self.t = sum(self.two[i - 1] * self.f[n - i] for i in k)

    def apart(self, m, K):                 # K_a = k <= K, and one given vertex outside
        k = np.arange(1, min(K, m - 1) + 1)
        return self.P[m][:len(k)] * (m - k) / (m - 1)

    def small(self, M):
        n, P = self.n, self.P
        s = self.apart(n, M)
        tail = {m: P[m][:M].sum() for m in range(1, n + 1)}
        p2 = sum(s[i - 1] * tail[n - i] for i in range(1, M + 1))
        m = sum(s[i - 1] * (i - 1) / (n - 2) * tail[n - i] for i in range(1, M + 1))
        if 2 * M >= n:
            return s.sum(), p2
        p3 = sum(self.two[i - 1] * P[n - i][j - 1] * (n - i - j) / (n - i - 1) * tail[n - i - j] for i in range(1, M + 1) for j in range(1, M + 1))
        return s.sum(), p2, p3, m, P[n][M:n // 2].sum()


def lB(x, k):
    return -x * k + (k - 1) * log(x * k) - lgamma(k + 1)


def W(x, c, n, M, extra=False):
    return sum(exp(lB(x, k) + (c * x * k * k - k * (k - 1) / 2) / n) * ((k - 1) / (n - 2) if extra else 1) for k in range(1, M + 1))


tests = failures = 0
E1 = 1 + 1e-10


def check(ok, name, q):
    global tests, failures
    tests += 1
    if not ok:
        failures += 1
        print("FAILS", name, q.n, q.x)


for n in (24, 60, 76, 110):
    for x in (1.44, 1.7, 2, 2.5, 3, 4, 5, 7, 10, 12, 20, 40):
        if x > n * log(2):
            continue
        q, M = Exact(n, x), n // 8
        y, f, t = q.y, q.f[n], q.t
        s, p2, p3, m, mu = q.small(M)
        D, E, u = 4 * y * t - 3 * f * f, y ** (3 * n - 6), 1 - y
        check(t * (2 - f) * E1 >= f * f, "Lemma 4", q)
        for delta in (0.2, 0.4, 0.6):
            phi = min(q.f[j] for j in range(2, n) if j < (1 - delta) * n)
            if phi >= f:
                check(t * (2 - phi) * E1 >= f * f - (phi - f) * q.small(int(delta * n))[1], "Lemma 5", q)
        check(y * p2 * E1 >= s * s, "Lemma 6 (i)", q)
        check(2 * s - p2 <= f * E1 and f <= (2 * s - p2 + 2 * mu) * E1, "Lemma 6 (ii)", q)
        check(t * E1 >= 3 * p2 - 2 * p3 - 6 * m, "Lemma 6 (iii)", q)
        L = 12 * (y * p2 - s * s) + 12 * s * p2 - 3 * p2 * p2 - 8 * y * p3 - 24 * y * m - 24 * s * mu - 12 * mu * mu
        check(D >= L - 1e-10 * f * f, "Lemma 6 (iv)", q)
        w = W(x, 1.5, n, M)
        check(p3 <= W(x, 2, n, M) ** 3 * E1 and p2 <= w * w * E1 and m <= w * W(x, 1.5, n, M, True) * E1 and s <= w * E1, "Lemma 7 (b)", q)
        if x >= 2 * log(2):
            check(y * s * E1 >= sum(exp(lB(x, k)) for k in range(1, M + 1)), "Lemma 7 (c)", q)
        for k in range(1, n):
            p = q.P[n][k - 1]
            if p < 1e-290:                 # below the range of double precision
                continue
            check(log(p) <= lB(x, k) + (x * k * k - k * (k - 1) / 2) / n + 1e-9, "Lemma 7 (a)", q)
            th, v = -math.expm1(-x * k / n), k / n
            if v < th:
                check(log(p) <= -(n - 1) * (v * log(v / th) + (1 - v) * (log(1 - v) + x * v)) + 1e-9, "Lemma 7 (d)", q)
        if n >= 60 and x >= 7:
            if D > 1e-9 * f * f:           # otherwise the difference is lost in double precision
                check(D >= 2 * E, "Proposition 8", q)
                print("n=%-3d x=%-4g D/y^(3n-6) = %.2f, leading form %.2f" % (n, x, D / E, 4 - 40 * u + (24 * n - 36) * u * u))
print("tests %d, failures %d" % (tests, failures))
if failures:
    raise SystemExit(1)

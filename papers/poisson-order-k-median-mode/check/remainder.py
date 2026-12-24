"""A test of Lemma 8 in floating point, not a part of the proof: the integral J(xi) by numerical quadrature, against F(xi) and the bound R from bounds.py."""
import random
import numpy as np
import bounds as B

nodes, weights = np.polynomial.legendre.leggauss(40)


def H(q, k, lam, d):
    j, total = np.arange(1, k + 1)[:, None], 0.0
    ends = np.linspace(0, np.pi, 20 * k + 100)
    for a, b in zip(ends[:-1], ends[1:]):
        t = (a + b) / 2 + (b - a) / 2 * nodes
        A = (2 * np.sin(j * t / 2) ** 2).sum(0)
        u = d * t - lam * (j * t - np.sin(j * t)).sum(0)
        total += (b - a) / 2 * float((weights * np.exp(-lam * A) * np.sin(u) * np.sin(t / 2) ** q).sum())
    return total


random.seed(1)
largest, count = 0.0, 0
for k in (2, 2, 3, 4, 5, 7, 9, 12, 20, 35):
    for q, first in ((-1, 18), (1, 40)):
        lam = random.uniform(1, 3) * (1 + first / k)
        K = 2 * k + 1
        c, L, x0 = 1 - 1 / K ** 2, lam * K, 2 + q
        xi = x0 + random.uniform(-5, 5) / K
        sigma, g = (L * K * K * c / 24) ** 0.5, (6 * c / (64 * L)) ** 0.5
        J = H(q, k, lam, K * c * xi / 16) * sigma * (2 * sigma) ** q / (g * (np.pi / 2) ** 0.5)
        F = xi - x0 + float(B.C(q, B.I(xi), B.I(8) / (K * K - 1), B.I(c), 1 / B.I(K) ** 2).a) / L
        R = float(B.remainder(q, K, L, xi, B.S0[1]).b)
        if abs(J - F) > R:
            raise SystemExit(f"VIOLATION of Lemma 8 at q={q} k={k} lambda={lam} xi={xi}")
        largest, count = max(largest, abs(J - F) / R), count + 1
print(f"{count} random cases, |J - F| <= R in all of them, largest ratio {largest:.4f}")

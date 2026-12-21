"""Independent implementation of the rho_k formula (TARGET.md / proof.md (1)),
written from the statement only, plus the survival-time form (7) as a cross-check.
A count law is a length-(k+1) mass vector on {0..k} (capped)."""
import numpy as np
from math import lgamma, exp, log
import sys


def cap(m, k):
    out = np.zeros(k + 1)
    out[:k] = m[:k]
    out[k] = max(0.0, 1.0 - m[:k].sum())
    return out


def conv(a, b, k):
    c = np.convolve(a, b)
    out = c[:k + 1].copy()
    out[k] += c[k + 1:].sum()
    return out


def pois(mu, k):
    m = np.array([exp(-mu + r * log(mu) - lgamma(r + 1)) if mu > 0 else float(r == 0) for r in range(k)])
    return cap(np.append(m, 0), k)


def binom(n, p, k):
    m = np.zeros(k + 1)
    for r in range(min(n, k - 1) + 1):
        if p in (0.0, 1.0):
            m[r] = float((p == 1.0 and r == n) or (p == 0.0 and r == 0))
        else:
            m[r] = exp(lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1) + r * log(p) + (n - r) * log1m(p))
    return cap(m, k)


def log1m(p):
    return np.log1p(-p)


def ratio_operator(laws, k):
    """laws: list of k-1 capped mass vectors (index 0..k). Operator form."""
    a = np.zeros(k + 1)  # 1-based a[1..k]
    a[1] = 1.0
    t = np.zeros(k + 1)
    for j in range(1, k):
        t[j] = a[j]
        x = laws[j - 1]
        new = a.copy()
        for r in range(j + 1, k + 1):
            new[r] = sum(x[s] * a[max(j, r - s)] for s in range(k + 1))
        a = new
    t[k] = a[k]
    B = t[1:].sum()
    S = np.zeros(k + 1); S[0] = 1.0
    D = 1 + k * t[k]
    for j in range(1, k):
        S = conv(S, laws[j - 1], k)
        D += (t[j] - t[j + 1]) * (np.arange(k + 1) * S).sum()
    return B / D, t, B, D


def ratio_survival(laws, k):
    """Form (7): T = first j<k with S_j<j else k; B=E T; D = 1+E U."""
    # distribution of (alive, S_j capped) by DP
    dist = {0: 1.0}  # S value -> prob, alive
    PT = np.zeros(k + 1)
    for j in range(1, k):
        nd = {}
        for s, pr in dist.items():
            for x, px in enumerate(laws[j - 1]):
                if px == 0: continue
                s2 = min(k, s + x)
                if s2 < j:
                    PT[j] += pr * px
                else:
                    nd[s2] = nd.get(s2, 0) + pr * px
        dist = nd
    PT[k] = sum(dist.values())
    B = sum(j * PT[j] for j in range(1, k + 1))
    S = np.zeros(k + 1); S[0] = 1.0
    EU = k * PT[k]
    for j in range(1, k):
        S = conv(S, laws[j - 1], k)
        EU += PT[j] * (np.arange(k + 1) * S).sum()
    return B / (1 + EU)


if __name__ == "__main__":
    k = 3
    rng = np.random.default_rng(1)
    worst = 0
    for _ in range(2000):
        laws = []
        for j in range(k - 1):
            L = pois(rng.exponential(2), k)
            L = conv(L, binom(int(rng.integers(1, 5)), rng.random(), k), k)
            laws.append(L)
        r1 = ratio_operator(laws, k)[0]; r2 = ratio_survival(laws, k)
        worst = max(worst, abs(r1 - r2))
    print("operator vs survival max diff k=3:", worst)

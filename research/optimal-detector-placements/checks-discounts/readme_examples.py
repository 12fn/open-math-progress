"""The small examples in the section "Three further results" of README.md.
 1, 2  best placements for many detectors, by local search on the exact value (45 digits; not proved to be optimal). Needs mpmath.
 3     the discounted rule with factor 1/2, and perfect detection with fewer places than detectors: exact, all placements listed.
usage: readme_examples.py"""
import os, sys
from fractions import Fraction as Q

def parts(n, k, cap=None):
    cap = n if cap is None else cap
    if n == 0:
        yield ()
    elif k:
        for a in range(min(n, cap), 0, -1):
            for r in parts(n - a, k - 1, a):
                yield (a,) + r

def value(v, f, b):                       # 1 + b(1-f^v1)[1 + b(1-f^v2)[1 + ...]]
    x = Q(1)
    for s in reversed(v):
        x = 1 + b * (1 - f ** s) * x
    return x

def ladder(n, k, b, steps=100):
    """optimal placements at P_F = 1/steps, 2/steps, ...; ties are listed"""
    P = list(parts(n, k)); last = None
    for i in range(1, steps):
        x = [value(v, Q(i, steps), b) for v in P]
        best = [v for v, y in zip(P, x) if y == max(x)]
        if best != last:
            print("   from P_F =", i / steps, "on:", *best)
            last = best

print("3a. 5 detectors, enough places, each further place counts half as much as the one before")
ladder(5, 5, Q(1, 2))
print("    the same without a discount")
ladder(5, 5, Q(1))
print("3b. perfect detection, 5 detectors on 3 places (at most 2 of them are used)")
ladder(5, 2, Q(1))

try:
    from mpmath import mpf, sqrt
except ImportError:
    print("SKIPPED: examples 1 and 2 need mpmath")
    sys.exit(0)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "audit-opus-discounts"))
import big

def best(M, f, d, S=14):
    m = big.Mod(M, f * sqrt(mpf(M)), S=S, d=d); res = []
    for sizes in ((3,), (2,), (2, 3, 4), (1, 5), (9, 1)):
        c = [0] * (S + 1); left = M
        for s in sizes:
            c[s] = M // len(sizes) // s; left -= s * c[s]
        c[1] += left
        res.append(big.climb(m, c))
    v, c = max(res)
    assert all(e == c for _, e in res), "the starts disagree"
    return c

print("1. detection rate 0.72")
M = 5 * 10 ** 7; out = []
for name, nu in (("1/(4 sqrt M)", mpf(1) / 4), ("1/sqrt M", mpf(1))):
    c = best(M, nu / sqrt(mpf(M)), mpf(18) / 25, S=9); out.append(c)
    print(f"   M = {M}, P_F = {name} = {float(nu / sqrt(mpf(M))):.6f}: detectors by size of group",
          {s: f"{100 * s * n / M:.2f}%" for s, n in enumerate(c) if n}, "places used", f"{sum(c):,}", "largest group", max(s for s, n in enumerate(c) if n))
assert big.inc(*out)
print("   the two cannot be compared")
print("2. M = 1000, P_F = 2/M; the limit share is log 2/2 = 34.7%")
for d in ("0.3", "0.72", "0.95"):
    c = best(1000, mpf(2) / 1000, mpf(d))
    print(f"   detection rate {d}: groups by size", {s: n for s, n in enumerate(c) if n}, f"alone: {c[1] / 10:.1f}%")

"""Independent count. Exact integer part + float Y from my own KS numerics (cross-check only)."""
from math import gcd
import numpy as np
from ks import indices

def cands(q):
    # integers p with 12q/100 < p < 13q/100, exact
    return [p for p in range(12 * q // 100 + 1, 13 * q // 100 + 1) if 100 * p < 13 * q and 100 * p > 12 * q]

# exact: q=392
c392 = cands(392)
print("q=392 candidates", c392, "coprime:", [p for p in c392 if gcd(p, 392) == 1])

# own Y(x) polynomial from own monodromy
hs = np.linspace(0.4140, 0.4360, 61)
S = np.array([indices(h)[:2] for h in hs])
x = np.arccos(S[:, 0]) / (2 * np.pi); y = np.arccos(S[:, 1]) / (2 * np.pi)
cf = np.polynomial.Polynomial.fit(x, y, 12)
print("fit residual max", np.abs(cf(x) - y).max())
Y = lambda t: cf(t)

nopair, fails, minmargin = [], [], (9, None)
for q in range(396, 10**6, 4):
    cs = [p for p in cands(q) if gcd(p, q) == 1]
    if not cs:
        fails.append((q, "no coprime p")); continue
    pair = any(p + 2 in cs for p in cs)
    if not pair:
        nopair.append(q)
    if q <= 5000 or not pair:
        best = max(abs(q * Y(p / q) - round(q * Y(p / q))) for p in cs)
        if best < minmargin[0]:
            minmargin = (best, q)
        if best < 1e-4:
            fails.append((q, "all coprime p have qY ~ integer", best))
print("q in [396,1e6) with no coprime p or no good p:", fails[:20], len(fails))
print("q without coprime pair p,p+2:", len(nopair), nopair)
print("worst (best-numerator distance of qY to Z) over q<=5000 and no-pair q:", minmargin)
# smaller q: which multiples of 4 below 396 fail (A) by my float Y?
bad = []
for q in range(4, 396, 4):
    cs = [p for p in cands(q) if gcd(p, q) == 1]
    if not any(abs(q * Y(p / q) - round(q * Y(p / q))) > 1e-6 for p in cs):
        bad.append(q)
print("multiples of 4 below 396 failing (A):", bad[-10:], "largest", max(bad))

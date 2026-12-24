"""N = 5 (Theorem 1): the identities of the proof, exactly, and tests of the formulas and of the monotone quantities on random data."""
import random
import sympy as sp
from mpmath import mp
from ratios import turning_points, zeros

s, z, w, s1, s2, s3, s4 = sp.symbols("s z w sigma1:5", positive=True)
S, ga = s + z + 1, 1 - s2
A, q, v = (s + s2) / S, s / (1 + z), w / (1 + s / (1 + z))
F = lambda t, y: (1 + t * y) / (1 + y)
R1 = s1 * (s + s2) / (s + 1) * (s + 1 + s3 * z) / S * F(s4, v)
R2 = (1 - s1) * s2 * F(s3, z) * F(s4, w)
R4 = (1 - s3) * s4 * (z + ga) / (z + 1) * F(1 - s1, q)
d = [s, 1, z, w * (1 + z)]                                      # gaps with d_2 = 1
r = [0]
for t in d:
    r.append(r[-1] + t)
x = [r[k] + t * d[k] for k, t in enumerate((s1, s2, s3, s4))]
for k, R in ((0, R1), (1, R2), (3, R4)):
    residue = sp.prod([r[k] - t for t in x]) / sp.prod([r[k] - t for j, t in enumerate(r) if j != k])
    assert sp.simplify(residue - R) == 0
print("(E1), (E2), (E4) follow from the residue formula: correct")
assert sp.simplify((z + ga) / (z + 1) * F(1 - s1, q) - (s1 * (1 - A) + (1 - s1) * (z + ga) / (z + 1))) == 0
assert sp.simplify((z + ga) * A / (1 - A) - (s + s2)) == 0
assert sp.simplify((s + s2) / (s + 1) * (s + 1 + s3 * z) / S - ((1 - s3) * A + s3 * (s + s2) / (s + 1))) == 0
print("the three identities with A = (s + sigma2)/(s + z + 1): correct")

mp.dps = 30
rng = random.Random(5)
worst, steps, bad = mp.mpf(0), 0, 0
for _ in range(100):
    m = [mp.exp(rng.gauss(0, 1)) for _ in range(5)]
    d = [mp.exp(rng.gauss(0, 1)) for _ in range(4)]
    r = zeros(d)
    x, n = turning_points(r, m), sum(m)
    g = [(x[k] - r[k]) / d[k] for k in range(4)]
    E2 = lambda z, w: (1 - g[0]) * g[1] * F(g[2], z) * F(g[3], w)
    E4 = lambda z, q: (1 - g[2]) * g[3] * (z + 1 - g[1]) / (z + 1) * F(1 - g[0], q)
    E1 = lambda s, z, v: g[0] * (s + g[1]) / (s + 1) * (s + 1 + g[2] * z) / (s + 1 + z) * F(g[3], v)
    a, c, e = d[0] / d[1], d[2] / d[1], d[3] / (d[1] + d[2])
    worst = max(worst, abs(E2(c, e) - m[1] / n), abs(E4(c, a / (1 + c)) - m[3] / n), abs(E1(a, c, e / (1 + a / (1 + c))) - m[0] / n))
    last = None
    for j in range(-10, 11):                                     # shapes with the same (E2) and (E4), z growing
        t = c * (1 + mp.mpf(j) / 25)
        P = m[1] / n / ((1 - g[0]) * g[1] * F(g[2], t))
        Q = m[3] / n / ((1 - g[2]) * g[3] * (t + 1 - g[1]) / (t + 1))
        if not (g[3] < P < 1 and 1 - g[0] < Q < 1):
            last = None
            continue
        w, q = (1 - P) / (P - g[3]), (1 - Q) / (Q - (1 - g[0]))
        s = q * (1 + t)
        new = ((s + g[1]) / (s + t + 1), s, q, -w, -w / (1 + q), E1(s, t, w / (1 + q)))
        if last is not None:
            steps += 1
            bad += not all(p < y for p, y in zip(last, new))
        last = new
print("the three formulas on 100 random cases: largest error below 1e-25:", bool(worst < 1e-25))
print("with (E2), (E4) fixed and z growing: A, s, q, (E1) grow and w, v fall in", steps - bad, "of", steps, "steps")
assert worst < 1e-25 and bad == 0 and steps > 500

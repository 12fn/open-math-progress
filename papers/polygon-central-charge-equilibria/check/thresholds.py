"""The thresholds r_c, q+ and q-: the table of the paper, Theorem 3, and what is only computed. Numbers, not proof."""
from mpmath import binomial, cos, cot, e, fsum, log, mp, mpf, nstr, pi, sin, sqrt, zeta

from common import E, Q, side, thresholds

mp.dps = 30
half = mpf(1) / 2

print("Electric charges, beta = 1/2")
print("   n  r_c      q+         q-")
for n in (3, 4, 5, 6, 8, 12, 24):
    r, qp, qm = thresholds(n, half)
    print("%4d  %.4f  %9.6f  %9.4f" % (n, r, qp, qm))

r, qp, qm = thresholds(4, mpf(1))
assert max(abs(r - (sqrt(6) - sqrt(2)) / 2), abs(qp - (3 * sqrt(3) - 5) / 2), abs(qm - (3 * sqrt(3) + 5) / 2)) < mpf(10) ** -18
print("Square, beta = 1: the exact values agree to 18 digits")

print("\nLarge beta: q+ e beta / cot^(2 beta + 2),  (q- sin^(2 beta)/2 - 1) 4 beta / cot^2,  (c - r_c) 2 beta / c, all -> 1")
for n in (3, 4, 5, 8):
    out = []
    for b in (mpf(100), mpf(1600)):
        mp.dps = 60
        r, qp, qm = thresholds(n, b, 130)
        a = pi / n
        out += [qp * e * b / cot(a) ** (2 * b + 2), (qm * sin(a) ** (2 * b) / 2 - 1) * 4 * b / cot(a) ** 2, (cos(a) - r) * 2 * b / cos(a)]
        mp.dps = 30
    print("%4d  beta=100: %.3f %.3f %.3f   beta=1600: %.3f %.3f %.3f" % ((n,) + tuple(out)))
    assert all(abs(x - 1) < mpf("0.02") for x in out[3:])

print("\nSmall beta: r_c, q+ and q- - n, divided by the leading terms, all -> 1")
for n in (3, 4, 5, 6):
    out = []
    for b in (mpf(10) ** -4, mpf(10) ** -10):
        mp.dps = 60
        r, qp, qm = thresholds(n, b, 170)
        lead = (n - 2) * b * (2 * b / n) ** (mpf(2) / (n - 2))
        out += [r / (2 * b / n) ** (mpf(1) / (n - 2)), qp / lead, (qm - n) / lead]
        mp.dps = 30
    print("%4d  beta=1e-4: %.4f %.4f %.4f   beta=1e-10: %.4f %.4f %.4f" % ((n,) + tuple(out)))
    assert all(abs(x - 1) < mpf(10) ** -4 for x in out[3:])


def phi(b, x):
    "x sum over all odd multiples w of pi of (x^2 + w^2)^(-b-1). The far terms are expanded in x^2 and summed by the zeta function."
    K = 30
    near = fsum((x * x + ((2 * k + 1) * pi) ** 2) ** (-b - 1) for k in range(K))
    far = fsum(binomial(-b - 1, m) * x ** (2 * m) * (2 * pi) ** (-2 * (b + 1 + m)) * zeta(2 * (b + 1 + m), K + half) for m in range(10))
    return 2 * x * (near + far)


print("\nMany corners: C_beta, then q+ and q- divided by C_beta n^(2 beta + 1), both -> 1")
for b in (mpf(1) / 4, half, mpf(1), mpf(2)):
    lo, hi = mpf("0.2"), mpf(12)
    for _ in range(60):          # golden section
        s, t = lo + (hi - lo) * mpf("0.381966"), hi - (hi - lo) * mpf("0.381966")
        lo, hi = (s, hi) if phi(b, s) < phi(b, t) else (lo, t)
    C = phi(b, lo)
    out = []
    for n in (20, 320):
        r, qp, qm = thresholds(n, b, 50)
        out += [qp / (C * n ** (2 * b + 1)), qm / (C * n ** (2 * b + 1))]
    print("beta=%-4s C=%.6f   n=20: %.3f %.3f   n=320: %.3f %.3f" % ((nstr(b), C) + tuple(out)))

print("\nThe relation q- = U(r_c) + q+ / r_c^(2 beta), q- increasing in beta and log q- convex, on 13 exponents from 0.01 to 60")
grid = [mpf(10) ** (mpf(k) / 24 * log(6000, 10) - 2) for k in range(0, 25, 2)]
for n in (3, 4, 5, 6, 7, 8, 10):
    rows = [thresholds(n, b) for b in grid]
    for b, (r, qp, qm) in zip(grid, rows):
        u = fsum((1 + r * r - 2 * r * cos(side(n) - 2 * pi * j / n)) ** (-b) for j in range(n))
        assert abs(qm - u - qp / r ** (2 * b)) < mpf(10) ** -20 * qm
        assert 0 < qp < r ** (2 * b) * (qm - n)
    up = [all(x[k] < y[k] for x, y in zip(rows, rows[1:])) for k in range(3)]
    slope = [(log(y[2]) - log(x[2])) / (b2 - b1) for x, y, b1, b2 in zip(rows, rows[1:], grid, grid[1:])]
    assert up[2] and all(x < y for x, y in zip(slope, slope[1:]))
    assert up[0] and up[1] == (n >= 5)
    print("%4d  proved: q- increases, log q- is convex.  only computed: r_c increases, q+ %s" % (n, "increases" if up[1] else "rises and falls (proved)"))

for b in map(mpf, ("0.1", "0.5", "1", "3", "10")):
    rows = [thresholds(n, b, 50) for n in range(3, 21)]
    assert all(x[k] < y[k] for x, y in zip(rows, rows[1:]) for k in range(3))
print("only computed: r_c, q+ and q- increase with n, for n = 3 to 20 and beta = 0.1, 0.5, 1, 3, 10")

# the ring problem of celestial mechanics: Q(r) - q + (q + sigma) r^(2 beta + 2) = 0 on a side ray, r < 1, n = 7, beta = 1/2
n, p = 7, 3 * half
sigma = fsum(1 / (2 * sin(k * pi / n)) for k in range(1, n)) / 2
mass = lambda r: (Q(n, half, r, side(n)) + sigma * r ** (2 * p)) / (1 - r ** (2 * p))
lo, hi = mpf("0.6"), mpf("0.95")
for _ in range(60):
    s, t = lo + (hi - lo) * mpf("0.381966"), hi - (hi - lo) * mpf("0.381966")
    lo, hi = (s, hi) if mass(s) < mass(t) else (lo, t)
print("Rotating frame, n = 7, Newtonian masses: critical central mass %.4f (3.1008 from the formula printed by Croustalloudi, Fakis, Kalvouridis)" % mass(lo))
print("thresholds.py: all assertions hold")

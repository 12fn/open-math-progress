"""Tests for the page on circular light orbits around two black holes. Standard library only.

Identities: exact fractions at more points than the degree allows, which proves them.
Orbit counts: floating point, directly from the metric function U, without the parametrisation of the proof.
Every failed test stops the program with a non-zero exit code (no 'assert' is used).
"""
import math
import random
import sys
from fractions import Fraction as F

LOG_Q = math.log(3 * math.sqrt(3) / 4)            # logarithm of the critical mass ratio


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def n_of(s, z):
    return s * s - 9 * s + 18 + (9 * s - 22) * z * z


def f_of(s):
    return (s - 3) * (6 - s) / (9 * s - 22)


def p_s(s, z):
    return (s - 6 + 4 * z) / (2 * (s - 2 * z) * (s - 2))


def p_z(s, z):
    return (s - 3 - 5 * z) / ((1 + z) * (s - 2 * z))


def r_s(s, z):
    return 6 * z / (s * s - 4 * z * z)


def r_z(s, z):
    return 2 / (1 - z * z) - 6 * s / (s * s - 4 * z * z)


def identities():
    zs = [F(k, 31) for k in range(1, 26)]
    ss = [2 + F(k, 7) for k in range(1, 26)]
    for s in ss:
        for z in zs:
            ab, rho2 = s * s - 4 * z * z, s - 1 - z * z
            need(p_s(s, z) * r_z(s, z) - p_z(s, z) * r_s(s, z) == n_of(s, z) / ((s - 2) * (1 - z * z) * ab), "(3)")
            g = 3 * rho2 * (s + 2 * z * z) / ab
            det = (g - F(5, 2)) * (2 - g) - 36 * rho2 * z * z * (1 - z * z) ** 2 / ab ** 2
            need(det == -n_of(s, z) / (2 * ab), "determinant")
            # U_z = 0 and U + 2 rho U_rho = 0; with M1 = k r1^3/(1-z), M2 = k r2^3/(1+z) no root is left
            k = (1 - z * z) / (2 * (s - 2))
            u = 1 + k * (s - 2 * z) / (1 - z) + k * (s + 2 * z) / (1 + z)
            u_rho_over_rho = -k / (1 - z) - k / (1 + z)
            need(u + 2 * rho2 * u_rho_over_rho == 0 and u == 2 * rho2 / (s - 2), "orbit conditions")
    count = 0
    for k in range(1, 200):
        s = F(5, 2) + F(k, 11)
        f = f_of(s)
        if f in (0, 1) or s * s == 4 * f:
            continue
        slope = (F(9 - 2 * s) * (9 * s - 22) - 9 * (s - 3) * (6 - s)) / (9 * s - 22) ** 2      # f'(s)
        lhs = 6 * f / (s * s - 4 * f) + (2 / (1 - f) - 6 * s / (s * s - 4 * f)) * slope / 2
        need(lhs == -4 * (s - 3) * (3 * s - 14) / ((s - 2) * (s + 2) * (9 * s - 22)), "(4)")
        count += 1
    need(count > 150, "(4), number of points")
    for k in range(1, 40):                        # equal masses off the symmetry plane
        p = 1 + F(k, 3)
        z = (p ** 3 - 1) / (p ** 3 + 1)
        s = 2 * (p * p + p + 1) * (p * p + 1) / ((p * p - p + 1) * (p + 1) ** 2)
        need((s + 2 * z) == p * p * (s - 2 * z) and s > 2, "equal masses, position")
        m2 = 4 * p * p * (p * p + p + 1) ** 3 / ((p + 1) ** 4 * (p * p - p + 1) ** 3)
        need(((1 + z) / (2 * (s - 2))) ** 2 * (s - 2 * z) ** 3 == m2, "equal masses, mass")
        need(1 / p - 2 / (p + 1) + F(3, 2) * ((2 * p + 1) / (p * p + p + 1) - (2 * p - 1) / (p * p - p + 1))
             == (1 - p) / (p * (p + 1)) + 3 * (1 - p * p) / (p ** 4 + p * p + 1), "equal masses, slope")
    print("identities of the proof: exact")


def masses(s, z):
    return ((1 + z) * (s - 2 * z) ** 1.5 / (2 * (s - 2)), (1 - z) * (s + 2 * z) ** 1.5 / (2 * (s - 2)))


def boundary(s):                                  # the closed formula
    return masses(s, math.sqrt(max(0.0, f_of(s))))


def by_hand():
    """Equal masses, distance d = M, in units with d = 2: the four orbits of the example."""
    phi = (1 + math.sqrt(5)) / 2
    for rho2, z in ((3, 0), (5 + 2 * math.sqrt(5), 0), (math.sqrt(5) / phi, 1 / phi), (math.sqrt(5) / phi, -1 / phi)):
        r1, r2 = math.sqrt(rho2 + (z - 1) ** 2), math.sqrt(rho2 + (z + 1) ** 2)
        u = 1 + 2 / r1 + 2 / r2
        need(abs((1 - z) / r1 ** 3 - (1 + z) / r2 ** 3) < 1e-12, "example, U_z")
        need(abs(u - 4 * rho2 * (1 / r1 ** 3 + 1 / r2 ** 3)) < 1e-12, "example, U + 2 rho U_rho")
        need((n_of(rho2 + z * z + 1, z) < 0) == (rho2 == 3), "example, stable orbit")
    print("example with equal masses and d = M: four orbits, the one at rho^2 = 3 is stable")


def special_points():
    table = ((3.0, 1.5 * math.sqrt(3), 1.5 * math.sqrt(3)), (14 / 3, 2.0, 8 / (3 * math.sqrt(3))),
             (6.0, 0.75 * math.sqrt(6), 0.75 * math.sqrt(6)))
    for s, x, y in table:
        a, b = boundary(s)
        need(abs(a - x) < 1e-12 and abs(b - y) < 1e-12, f"boundary at s = {s}")
        print(f"boundary at s = {s:.4f}: 2M1/d = {a:.6f}, 2M2/d = {b:.6f}")
    x, y = boundary(14 / 3)
    need(abs(y / x - 4 * math.sqrt(3) / 9) < 1e-12, "critical ratio")
    print(f"critical ratio M2/M1 = {y / x:.6f}, (M1-M2)/(M1+M2) = {(x - y) / (x + y):.6f}")
    # leading terms at the cusps
    t = 1e-3
    for sign in (1, -1):
        a, b = boundary(14 / 3 + sign * t)
        need(abs((math.log(a / b) - LOG_Q) / t ** 2 + 27 / 320) < 1e-3, "cusp, ratio")
        need(abs((math.log(a / 2)) / (sign * t) ** 3 + 27 / 1600) < 1e-3, "cusp, mass")
    z = 1e-2
    s = 3 + 5 * z * z / 3
    for _ in range(50):
        s -= (f_of(s) - z * z) / 0.6
    a, b = masses(s, z)
    need(abs(math.log(a / (1.5 * math.sqrt(3))) / z ** 2 + 5 / 3) < 0.05, "cusp on the diagonal, mass")
    need(abs(math.log(a / b) / z ** 3 - 40 / 27) < 0.05, "cusp on the diagonal, ratio")
    # Nakashi and Igata (2019): larger mass 1, ratio 0.9, half distances 0.4679 and 0.5198
    lo, hi = both_sides(1 / 0.9)
    need(abs(1 / hi - 0.4679) < 1e-4 and abs(1 / lo - 0.5198) < 1e-4, "comparison with the literature")
    print(f"mass ratio 0.9: four orbits for half distances between {1 / hi:.4f} and {1 / lo:.4f} (larger mass 1)")


def both_sides(q):                                # m-(q) and m+(q) from the closed formula
    out = []
    for a, b in ((6.0, 14 / 3), (3.0, 14 / 3)):   # the ratio rises from a to b
        for _ in range(100):
            c = (a + b) / 2
            x, y = boundary(c)
            a, b = (c, b) if x / y < q else (a, c)
        out.append(boundary((a + b) / 2)[0])
    return out


def predicted(x, y):
    x, y = max(x, y), min(x, y)
    if math.log(x / y) >= LOG_Q:
        return 2
    lo, hi = both_sides(x / y)
    return 4 if lo < x < hi else 2


GRID = [math.tanh(t / 250) for t in range(-3600, 3601)]


def counted(m1, m2):
    """Holes at z = 1 and z = -1. Follow the curve U_z = 0 and count sign changes of U + 2 rho U_rho."""
    q = m1 / m2
    ends = ((q - 1) / (q + 1), (1 - q * q) / (1 + q * q))           # where the curve goes to infinity or to a hole
    fine = [e + sign * 10 ** (-t / 40) for e in ends for sign in (1, -1) for t in range(12, 360)]
    changes, last = 0, None
    for z in sorted(GRID + [z for z in fine if -1 < z < 1]):
        w = (m1 * (1 - z) / (m2 * (1 + z))) ** (2 / 3)             # (r1/r2)^2 on the curve
        s = 2 * z * (1 + w) / (1 - w) if abs(w - 1) > 1e-14 else math.inf
        rho2 = s - 1 - z * z
        if not 0 < rho2 < math.inf:
            last = None
            continue
        r1, r2 = math.sqrt(s - 2 * z), math.sqrt(s + 2 * z)
        g = 1 + m1 / r1 + m2 / r2 - 2 * rho2 * (m1 / r1 ** 3 + m2 / r2 ** 3)
        if last is not None and (g > 0) != (last > 0):
            changes += 1
        last = g
    return changes


def orbits():
    rng = random.Random(19)
    seen = {2: 0, 4: 0}
    while sum(seen.values()) < 300:
        x, y = rng.uniform(1.3, 2.8), rng.uniform(1.3, 2.8)
        if abs(math.log(x / y)) > 0.01:
            c = counted(x, y)
            need(c == predicted(x, y), f"count for {x, y}")
            seen[c] += 1
    print(f"300 random pairs of masses near the region: {seen[2]} with two orbits, {seen[4]} with four, as predicted")
    pairs = 0
    for k in range(1, 26):
        q = 1 + k / 100
        lo, hi = both_sides(q)
        for edge, inward in ((lo, 1), (hi, -1)):
            for side, count in ((inward, 4), (-inward, 2)):
                x = edge + side * 0.05 * (hi - lo)
                need(counted(x, x / q) == count, f"count next to the boundary, ratio {q}, {x}")
                pairs += 1
    print(f"{pairs} pairs of masses just inside or outside the boundary: four and two orbits, as predicted")
    for _ in range(60):
        x, y = math.exp(rng.uniform(-5, 5)), math.exp(rng.uniform(-5, 5))
        need(counted(x, y) == predicted(x, y), f"count for {x, y}")
    print("60 random pairs of masses between 0.007 and 148: as predicted")


if __name__ == "__main__":
    identities()
    by_hand()
    special_points()
    orbits()
    print("ALL TESTS PASS")

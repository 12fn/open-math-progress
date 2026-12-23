"""Tests for the page on spiroplots with three points. Standard library only.

Parts 1 and 2 are exact. Parts 3 to 6 use floating point numbers.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import cmath
import math
import random
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


class G:
    """x + y sqrt(-d) with fractions x, y; here d = 1 or d = 15."""

    def __init__(self, x, y=0, d=1):
        self.x, self.y, self.d = F(x), F(y), d

    def __add__(self, o):
        return G(self.x + o.x, self.y + o.y, self.d)

    def __sub__(self, o):
        return G(self.x - o.x, self.y - o.y, self.d)

    def __mul__(self, o):
        if not isinstance(o, G):
            return G(self.x * o, self.y * o, self.d)
        return G(self.x * o.x - self.d * self.y * o.y, self.x * o.y + self.y * o.x, self.d)

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.x == o.x and self.y == o.y

    def norm(self):
        return self.x ** 2 + self.d * self.y ** 2


def turn(z, p, q, w):                               # the definition of one step: turn z[p], z[q] about their midpoint
    z, m, h = list(z), F(1, 2) * (z[p] + z[q]), F(1, 2) * (z[p] - z[q])
    z[p], z[q] = m + w * h, m - w * h
    return z


def centred(z):
    c = F(1, 3) * (z[0] + z[1] + z[2])
    return [x - c for x in z]


def plot(z, steps, rounds):
    """For every (step, moved point) the list of its places, one for each round. steps: (p, q, w)."""
    out = {}
    for _ in range(rounds):
        for k, (p, q, w) in enumerate(steps):
            z = turn(z, p, q, w)
            out.setdefault((k, p), []).append(z[p])
            out.setdefault((k, q), []).append(z[q])
    return out


# ---------- Part 1: the example cos = 3/5, start (0,0), (0,10), (10,10), exactly ----------
w = G(F(3, 5), F(4, 5))
places = plot(centred([G(0), G(0, 10), G(10, 10)]), [(0, 1, w), (1, 2, w)], 12)
r = [p.norm() for p in places[0, 0]]
need(r[0] == F(200, 9) and r[1] == F(68, 9), "distances of v1 after the first step of rounds 1 and 2")
det, tr = w * w, F(9, 5) * w                        # 2 cos(phi) = 9/5
for seq in places.values():
    need(all(seq[t + 2] == tr * seq[t + 1] - det * seq[t] for t in range(10)), "recursion for cos = 3/5")
print("cos = 3/5: squared distance of v1 from the centre after rounds 1 and 2:", r[0], "and", r[1])

# ---------- Part 2: the example cos = -1/4, exactly: eigenvalues w^(-2) and w^4 ----------
w = G(F(-1, 4), F(1, 4), 15)                        # sin = sqrt(15)/4
bar = G(w.x, -w.y, 15)
one, two = bar * bar, w * w * w * w
need(one + two == F(11, 8) * w and one * two == w * w and one * one * two == G(1, 0, 15), "eigenvalues for cos = -1/4")
places = plot(centred([G(0, 0, 15), G(3, 1, 15), G(-2, 2, 15)]), [(0, 1, w), (1, 2, w)], 12)
for seq in places.values():
    need(all(seq[t + 2] == (one + two) * seq[t + 1] - one * two * seq[t] for t in range(10)), "recursion for cos = -1/4")
print("cos = -1/4: the eigenvalues are w^(-2) and w^4 with w = exp(i alpha), so the square of one times the other is 1")


# ---------- Part 3: the formula for the eigenvalues, random angles ----------
def unit(degrees):
    return cmath.exp(1j * math.radians(degrees))


def parts(seq, l1, l2):                             # A, B with z_t = A l1^t + B l2^t
    b = (seq[1] - l1 * seq[0]) / (l2 - l1)
    return seq[0] - b, b


def eigen(a, b):                                    # two steps (v1, v2, a), (v2, v3, b), angles in degrees
    x, y = math.radians(a) / 2, math.radians(b) / 2
    phi = math.degrees(math.acos(math.cos(x - y) - math.sin(x) * math.sin(y) / 2))
    return unit((a + b) / 2 + phi), unit((a + b) / 2 - phi)


rng = random.Random(4)
for _ in range(300):
    a, b = rng.uniform(-180, 180), rng.uniform(-180, 180)
    z = centred([complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)])
    l1, l2 = eigen(a, b)
    for (k, p), seq in plot(z, [(0, 1, unit(a)), (1, 2, unit(b))], 40).items():
        A, B = parts(seq, l1, l2)
        need(all(abs(A * l1 ** t + B * l2 ** t - seq[t]) < 1e-9 / abs(l1 - l2) for t in range(40)), "formula for z_t")
print("formula for the positions: 300 random pairs of angles agree")


# ---------- Part 4: rational sums, count the ellipses ----------
def ellipses(z, steps, N, rounds=600):
    """Fit x^2 a + x y b + y^2 c = 1 to each residue class of rounds mod N, test all points, count the different fits."""
    found = []
    for seq in plot(centred(z), steps, rounds).values():
        for j in range(N):
            pts = seq[j::N]
            rows = [(p.real ** 2, p.real * p.imag, p.imag ** 2) for p in pts]
            best = max(((i, k) for i in range(1, 30) for k in range(i)), key=lambda t: abs(det3(rows[0], rows[t[0]], rows[t[1]])))
            tri = [rows[0], rows[best[0]], rows[best[1]]]
            d = det3(*tri)
            need(abs(d) > 1e-6, "general position")
            fit = [det3(*[tuple(1 if c == k else row[c] for c in range(3)) for row in tri]) / d for k in range(3)]
            need(all(abs(sum(f * x for f, x in zip(fit, row)) - 1) < 1e-8 for row in rows), "all points on one centred ellipse")
            need(4 * fit[0] * fit[2] > fit[1] ** 2, "it is an ellipse")
            if all(max(abs(f - g) for f, g in zip(fit, old)) > 1e-7 for old in found):
                found.append(fit)
    return len(found)


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]))


n = ellipses([0j, 10j, 10 + 10j], [(0, 1, 1j), (1, 2, 1j)], 2)
need(n == 8, "number of ellipses in panel (a) of the figure")
start = [0j, 10j, 11 + 7j]
for name, angles, expected in (("(90, 90)", (90, 90), 8), ("(90, -90)", (90, -90), 4), ("(90, 45)", (90, 45), 32),
                               ("(30, 30)", (30, 30), 24), ("(100, 53)", (100, 53), 160)):
    N = F(sum(angles), 360).denominator
    n = ellipses(start, [(0, 1, unit(angles[0])), (1, 2, unit(angles[1]))], N, 40 * N)
    need(n == 4 * N == expected, "number of ellipses for " + name)
    print("angles", name + ": N =", str(N) + ",", n, "ellipses")
n = ellipses(start, [(0, 1, 1j), (1, 2, 1j), (0, 2, 1j)], 4)
need(n == 8, "number of ellipses for the triangle")
print("angles (90, 90, 90) on the three sides of the triangle: N = 4,", n, "ellipses (the bound 2rN is 24)")

# ---------- Part 5: the angle 147.35 degrees, circles that are not centred ----------
start = [0j, 10j, 10 + 10j]
a = math.degrees(math.acos(-(3 + 8 * math.sqrt(2)) / 17))
l1, l2 = eigen(a, a)
need(abs(l2 - 1j) < 1e-12 and abs(l1 - unit(2 * a - 90)) < 1e-12, "eigenvalues i and exp(i(2 alpha - 90))")
for (k, p), seq in plot(centred(start), [(0, 1, unit(a)), (1, 2, unit(a))], 4000).items():
    A, B = parts(seq, l2, l1)
    need(all(abs(abs(seq[t] - A * 1j ** (t % 4)) - abs(B)) < 1e-9 for t in range(4000)), "four circles")
    need(abs(A) > 1 and abs(B) > 1, "proper circles away from the centre")
    print("angle %.4f, v%d after step %d: four circles of radius %.3f, their centres at distance %.3f from the centre of mass"
          % (a, p + 1, k + 1, abs(B), abs(A)))

# ---------- Part 6: the ring for cos = 3/5 ----------
a = math.degrees(math.acos(0.6))
l1, l2 = eigen(a, a)
for (k, p), seq in plot(centred(start), [(0, 1, unit(a)), (1, 2, unit(a))], 30000).items():
    A, B = parts(seq, l1, l2)
    low, high = abs(abs(A) - abs(B)), abs(A) + abs(B)
    need(all(low - 1e-9 < abs(z) < high + 1e-9 for z in seq), "all points in the ring")
    cells = {(int(20 * (abs(z) ** 2 - low ** 2) / (high ** 2 - low ** 2) - 1e-9), int((cmath.phase(z) / math.tau % 1) * 40)) for z in seq}
    need(len(cells) == 800, "all 800 cells of the ring are hit")
    print("cos = 3/5, v%d after step %d: ring from %.3f to %.3f, 30000 points hit all 800 cells" % (p + 1, k + 1, low, high))
print("ALL TESTS PASSED")

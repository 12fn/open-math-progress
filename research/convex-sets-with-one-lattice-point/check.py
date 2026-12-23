"""Tests for the page on convex sets with one interior lattice point. Standard library only.

Parts 1 to 4 are exact (fractions, and numbers a + b*sqrt(3) with fractions a, b). Part 5 uses floating point numbers.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import math
import sys
from fractions import Fraction as F

BOX = [(x, y) for x in range(-3, 4) for y in range(-3, 4)]


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


class S:
    """a + b sqrt(3) with fractions a, b, and the exact order."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = lift(o)
        return S(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return S(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-lift(o))

    def __mul__(self, o):
        o = lift(o)
        return S(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __radd__, __rmul__ = __add__, __mul__

    def __truediv__(self, o):
        o = lift(o)
        n = o.a ** 2 - 3 * o.b ** 2
        return self * S(o.a / n, -o.b / n)

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -1
        big = a * a - 3 * b * b                     # signs differ: the larger absolute value wins
        return (1 if big > 0 else -1) * (1 if a > 0 else -1)

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __eq__(self, o):
        return (self - o).sign() == 0

    def __float__(self):
        return float(self.a) + float(self.b) * math.sqrt(3)


def lift(x):
    return x if isinstance(x, S) else S(x)


def cross(a, b, c):
    """Positive if c lies to the left of the line from a to b."""
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def edges(P):
    return [(P[i], P[(i + 1) % len(P)]) for i in range(len(P))]


def need_convex(P, name):
    for a, b in edges(P):
        need(all(cross(a, b, c) > 0 for c in P if c is not a and c is not b), name + ": convex")


def centroid(P):
    A = x = y = F(0)
    for a, b in edges(P):
        k = a[0] * b[1] - b[0] * a[1]
        A, x, y = A + k, x + (a[0] + b[0]) * k, y + (a[1] + b[1]) * k
    return x / (3 * A), y / (3 * A)


def inside(P):
    """Lattice points in the interior."""
    return [q for q in BOX if all(cross(a, b, q) > 0 for a, b in edges(P))]


def widths2(P):
    """For each edge the square of the largest distance of a vertex from the line of the edge."""
    out = []
    for a, b in edges(P):
        m = max(cross(a, b, c) for c in P)
        out.append(m * m / ((b[0] - a[0]) ** 2 + (b[1] - a[1]) ** 2))
    return out


# ---------- Part 1: the quadrilateral K0 of the conjecture ----------
K0 = [(F(-1), F(-1)), (F(4, 3), F(-2, 3)), (F(2, 3), F(2, 3)), (F(-2, 3), F(4, 3))]
need_convex(K0, "K0")
need(centroid(K0) == (0, 0), "K0: centroid")
need(inside(K0) == [(0, 0)], "K0: interior lattice points")
need(widths2(K0) == [F(128, 25), 5, 5, F(128, 25)], "K0: widths")
print("K0: centroid (0, 0), one interior lattice point, width^2 =", min(widths2(K0)))

# ---------- Part 2: the example with denominator 300, and the hand computation ----------
P, Q, R, T = (-303, -300), (396, -196), (202, 200), (-194, 396)
need((Q[0] + T[0], Q[1] + T[1]) == R and (2 * P[0], 2 * P[1]) == (-3 * R[0], -3 * R[1]), "R = Q + S and P = -(3/2) R")
K = [(F(x, 300), F(y, 300)) for x, y in (P, Q, R, T)]
need_convex(K, "K")
need(centroid(K) == (0, 0), "K: centroid")
need(inside(K) == [(0, 0)], "K: interior lattice points")
rules = [(104, -699, 178188), (396, 194, 118792), (196, 396, 118792), (-696, 109, 178188)]      # u x + v y <= c, times 300
for (a, b), (u, v, c) in zip(edges((P, Q, R, T)), rules):
    need(u * a[0] + v * a[1] == c == u * b[0] + v * b[1], "K: line of an edge")
    need(all(u * z[0] + v * z[1] <= c for z in (P, Q, R, T)), "K: side of an edge")
for (u, v, c), top, square in zip(rules, (475168, 296980, 296980, 475168), (499417, 194452, 195232, 496297)):
    low = min(u * z[0] + v * z[1] for z in (P, Q, R, T))
    need(c - low == top and u * u + v * v == square, "K: numbers in the table of widths")
    need(top ** 2 > 5 * 300 ** 2 * square, "K: width above sqrt(5)")
w2 = widths2(K)
need(min(w2) == w2[2] == F(296980 ** 2, 90000 * 195232) == F(220492801, 43927200), "K: width")
need(min(w2) > 5, "K: width^2 > 5")
print("K: centroid (0, 0), one interior lattice point, width^2 =", min(w2), "= %.6f" % float(min(w2)))

# ---------- Part 3: the family K(e), 0 < e <= 1/81 ----------
values = [F(1, 81), F(1, 100), F(1, 1000), F(1, 10 ** 6)] + [F(k, 81 * 21) for k in range(1, 21)]
for e in values:
    q, s = (F(4, 3) * (1 - e), F(-2, 3) * (1 - 2 * e)), (F(-2, 3) * (1 - 3 * e), F(4, 3) * (1 - e))
    r = (q[0] + s[0], q[1] + s[1])
    p = (-F(3, 2) * r[0], -F(3, 2) * r[1])
    k = [p, q, r, s]
    need(p == (-1 - e, -1) and r == (F(2, 3) * (1 + e), F(2, 3)), "family: P and R")
    N = 3 - 3 * e - 2 * e * e
    need(q[0] * s[1] - q[1] * s[0] == F(4, 9) * N, "family: determinant")
    need(widths2(k) == [F(256, 9) * N ** 2 / (50 - 6 * e + 17 * e * e), F(25, 9) * N ** 2 / (5 - 14 * e + 13 * e * e),
                        F(25, 9) * N ** 2 / (5 - 12 * e + 8 * e * e), F(256, 9) * N ** 2 / (50 - 38 * e + 97 * e * e)],
         "family: the four edge widths")
    need_convex(k, "family")
    need(centroid(k) == (0, 0) and inside(k) == [(0, 0)] and min(widths2(k)) > 5, "family: it is a counterexample")
print("K(e): formulas and all conditions agree for", len(values), "values of e between 0 and 1/81")


# ---------- Part 4: the equilateral triangles ----------
def triangle(m, n):
    """Sides orthogonal to m and to m turned by 120 and 240 degrees, through (-1,1), (-1,0), (0,-1). n = |m|^2."""
    m = tuple(lift(z) for z in m)
    half = S(0, F(1, 2))
    m2 = (-F(1, 2) * m[0] - half * m[1], half * m[0] - F(1, 2) * m[1])
    m3 = (-m[0] - m2[0], -m[1] - m2[1])
    normals = (m, m2, m3)
    need(all(v[0] * v[0] + v[1] * v[1] == n for v in normals), "triangle: three normals of equal length")
    c = [v[0] * z[0] + v[1] * z[1] for v, z in zip(normals, ((-1, 1), (-1, 0), (0, -1)))]
    need(c[0] + c[1] + c[2] > 0, "triangle: not empty")
    corners = []
    for i in range(3):                              # the corner on sides i and i+1, by Cramer's rule
        u, v, a, b = normals[i], normals[(i + 1) % 3], c[i], c[(i + 1) % 3]
        d = u[0] * v[1] - u[1] * v[0]
        corners.append(((a * v[1] - b * u[1]) / d, (u[0] * b - v[0] * a) / d))
    need(all(S(2) > z and z > -2 for v in corners for z in v), "triangle: coordinates between -2 and 2")
    values = {q: [v[0] * q[0] + v[1] * q[1] - k for v, k in zip(normals, c)] for q in BOX}
    interior = [q for q in BOX if all(S(0) > t for t in values[q])]
    on = [q for q in BOX if not any(t > 0 for t in values[q]) and any(t == 0 for t in values[q])]
    need(interior == [(0, 0)], "triangle: interior lattice points")
    return normals, c, c[0] + c[1] + c[2], corners, on


n1, c1, h1, v1, on1 = triangle((1, 7), 50)
need(h1 == S(10, 4), "x + 7y = 6: sum of the three constants")
need(c1[0] == 6 and c1[1] == S(F(1, 2), F(7, 2)) and c1[2] == S(F(7, 2), F(1, 2)), "x + 7y = 6: constants")
e1 = S(F(5, 4), F(1, 4))                            # width of E1 divided by sqrt(2)
need(h1 / 10 > e1, "x + 7y = 6: wider than E1")     # h1/sqrt(50) = sqrt(2) h1/10
print("triangle on x + 7y = 6: one interior lattice point, on the sides", on1)
print("   corners", ", ".join("(%.4f, %.4f)" % (float(a), float(b)) for a, b in v1))
print("   width %.6f, conjectured best %.6f" % (float(h1) / math.sqrt(50), math.sqrt(2) * float(e1)))
print("   A/w^3 %.6f, conjectured minimum %.6f" % (math.sqrt(50 / 3) / float(h1), 1 / (math.sqrt(6) * float(e1))))
m = (S(-1, 1), S(3, 1))
n2, c2, h2, v2, on2 = triangle(m, S(16, 4))
need(c2[0] == 4 and c2[1] == S(1, 2) and c2[2] == 3, "best triangle: constants")
need(n2[1][0] == S(-1, -2) and n2[1][1] == S(0, -1) and n2[2][0] == S(2, 1) and n2[2][1] == -3, "best triangle: normals")
need(h2 * h2 == S(4, 1) * S(16, 4), "best triangle: height^2 = 4 + sqrt(3)")
need(S(4, 1) > 2 * e1 * e1 and S(4, 1) > h1 * h1 / 50, "best triangle: wider than both others")
print("best equilateral triangle: one interior lattice point, on the sides", on2)
print("   corners", ", ".join("(%.4f, %.4f)" % (float(a), float(b)) for a, b in v2))
print("   width %.6f, A/w^3 %.6f" % (math.sqrt(4 + math.sqrt(3)), 1 / math.sqrt(3 * (4 + math.sqrt(3)))))

# ---------- Part 5 (floating point): the widest quadrilateral found ----------
B = [(-1.012423042, -1.00197277), (1.324212629, -0.630916767), (0.669922374, 0.642330034), (-0.620418259, 1.331239837)]
need_convex(B, "best quadrilateral")
need(max(abs(z) for z in centroid(B)) < 1e-8, "best quadrilateral: centroid")
near = [max(-cross(a, b, q) for a, b in edges(B)) / 2 for q in ((1, 0), (0, 1), (-1, -1))]
need(max(abs(t) for t in near) < 1e-8, "best quadrilateral: (1,0), (0,1), (-1,-1) on the sides")
w = [math.sqrt(t) for t in widths2(B)]
need(abs(min(w) - 2.2428593) < 1e-7, "best quadrilateral: width")
print("widest quadrilateral found (numerical): edge widths", ", ".join("%.5f" % t for t in w))

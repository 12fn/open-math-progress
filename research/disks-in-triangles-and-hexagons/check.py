"""Checks for README.md and PROOF.md. Exact arithmetic: integers, fractions and numbers a + b*sqrt(3).
Standard library only, no floating point except for printing. Stops with a message at the first failure."""
import random
import sys
from fractions import Fraction as F
from math import isqrt


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


class S:
    """The number a + b*sqrt(3) with fractions a and b."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = lift(o)
        return S(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return S(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) - self

    def __mul__(self, o):
        o = lift(o)
        return S(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o):
        o = lift(o)
        d = o.a * o.a - 3 * o.b * o.b
        return self * S(o.a / d, -o.b / d)

    __radd__, __rmul__ = __add__, __mul__

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -1
        t = a * a - 3 * b * b                       # never 0 here, because sqrt(3) is irrational
        return (1 if t > 0 else -1) * (1 if a > 0 else -1)

    def __eq__(self, o):
        return (self - o).sign() == 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __float__(self):
        return float(self.a) + float(self.b) * 3 ** 0.5

    def __str__(self):
        return "%s + %s*sqrt3" % (self.a, self.b)


def lift(z):
    return z if isinstance(z, S) else S(z)


R3 = S(0, 1)


def cross(u, v):
    return u[0] * v[1] - u[1] * v[0]


def shoelace(P):
    t = lift(0)
    for i in range(len(P)):
        t = t + cross(P[i], P[(i + 1) % len(P)])
    return t / 2


def meet(n1, h1, n2, h2):
    """The common point of the lines n1.x = h1 and n2.x = h2."""
    d = cross(n1, n2)
    return ((h1 * n2[1] - h2 * n1[1]) / d, (n1[0] * h2 - n2[0] * h1) / d)


# ---------- Part 1: the two hexagons ----------
half = F(1, 2)
# unit normals of the six sides, once around, starting with the bottom side
U = [(S(0), S(-1)), (S(0, half), S(-half)), (S(0, half), S(half)), (S(0), S(1)), (S(0, -half), S(half)), (S(0, -half), S(-half))]
need(all(u[0] * u[0] + u[1] * u[1] == 1 for u in U), "unit normals")


def hexagon(h):
    """Side lengths, area and perimeter of the hexagon u_i.x <= h_i. Corner i lies on the sides i and i+1."""
    corner = [meet(U[i], h[i], U[(i + 1) % 6], h[(i + 1) % 6]) for i in range(6)]
    side = []
    for i in range(6):                              # direction of side i: the normal turned by 90 degrees
        d = (corner[i][0] - corner[i - 1][0], corner[i][1] - corner[i - 1][1])
        side.append(d[0] * -U[i][1] + d[1] * U[i][0])
        need(d[0] * U[i][0] + d[1] * U[i][1] == 0, "corner on the side")
    return side, shoelace(corner), sum(side, S(0))


def disks_fit(points, h):
    """Centres (x, j) stand for (x, j*sqrt3). No two disks overlap, and all lie in the hexagon."""
    for i, p in enumerate(points):
        need(all((p[0] - q[0]) ** 2 + 3 * (p[1] - q[1]) ** 2 >= 4 for q in points[:i]), "two disks overlap")
    for x, j in points:
        need(all(h[i] - 1 >= U[i][0] * x + U[i][1] * S(0, j) for i in range(6)), "a disk leaves the hexagon")


def H(m):
    """Area of the regular hexagon with side 2(m-1) + 2/sqrt3."""
    return S(12 * (m - 1), 6 * (m - 1) ** 2 + 2)


print("1. Hexagons: the bottom and the top side of the regular hexagon move up by sqrt3")
for m in range(2, 11):
    n = 3 * m * (m - 1) + 1
    s = S(2 * (m - 1), F(2, 3))
    old = [(x, j) for j in range(1 - m, m) for x in range(-(2 * m - 2 - abs(j)), 2 * m - 1 - abs(j), 2)]
    h = [S(1, m - 1)] * 6
    side, area, per = hexagon(h)
    need(len(old) == n and all(t == s for t in side) and area == H(m) == s * s * S(0, F(3, 2)), "regular hexagon")
    disks_fit(old, h)
    bottom = [p for p in old if p[1] == 1 - m]
    new = [p for p in old if p[1] != 1 - m] + [(x, m) for x in range(2 - m, m - 1, 2)]
    need(len(bottom) == m and len(new) == len(set(new)) == n - 1, "n - 1 disks remain")
    g = list(h)
    g[0], g[3] = g[0] - R3, g[3] + R3
    side2, area2, per2 = hexagon(g)
    disks_fit(new, g)
    need(all(side2[i] == (s + 2 if i % 2 == 0 else s - 2) for i in range(6)) and side2[1] > 0, "sides s + 2 and s - 2 in turn")
    need(area - area2 == S(0, 2) and per == per2 == S(12 * (m - 1), 4), "area smaller by 2 sqrt3, same perimeter")
    print("   n = %3d: area %9.4f    n - 1 = %3d: area %9.4f = %s" % (n, float(area), n - 1, float(area2), area2))


def bound4(n):
    """Theorem 4 of the paper for hexagons."""
    c = isqrt(12 * n - 4) + 1 - 3                   # the smallest integer >= sqrt(12n-3) - 3
    return S(2 * c, 2 * (n - 1) - c + 2)


for m in range(2, 301):
    n = 3 * m * (m - 1) + 1
    need(bound4(n) == H(m) and bound4(n - 1) == H(m) - S(0, 2), "Theorem 4 of the paper for n and n - 1")
for n in range(2, 3001):
    need(bound4(n) - bound4(n - 1) >= S(0, 2), "the bound rises by at least 2 sqrt3")
print("   the bound in Theorem 4 of the paper equals both areas, for m = 2 to 300")

# ---------- Part 2: Oler's inequality in the form used here ----------
print("2. Oler's inequality n <= A/(2 sqrt3) + P/4 + 1 for distances >= 2 (tested, not proved)")


def oler(A, P):
    return lift(A) / S(0, 2) + lift(P) / 4 + 1


for m in range(1, 60):
    need(oler(S(0, (m - 1) ** 2), 6 * (m - 1)) == F(m * (m + 1), 2), "equality for the triangle")
    need(oler(S(0, 6 * (m - 1) ** 2), 12 * (m - 1)) == 3 * m * (m - 1) + 1, "equality for the regular hexagon")
rnd = random.Random(1)


def hull(P):
    P = sorted(set(P))

    def chain(P):
        c = []
        for p in P:
            while len(c) > 1 and (c[-1][0] - c[-2][0]) * (p[1] - c[-2][1]) - (c[-1][1] - c[-2][1]) * (p[0] - c[-2][0]) <= 0:
                c.pop()
            c.append(p)
        return c
    return chain(P)[:-1] + chain(P[::-1])[:-1]


tests = 0
while tests < 300:                                  # triangular lattice: (i, j) stands for (2i + j, j*sqrt3)
    V = hull([(rnd.randint(0, 9), rnd.randint(0, 9)) for _ in range(rnd.randint(3, 7))])
    if len(V) < 3:
        continue
    E = [(V[i], V[(i + 1) % len(V)]) for i in range(len(V))]
    inside = sum(all((b[0] - a[0]) * (y - a[1]) - (b[1] - a[1]) * (x - a[0]) >= 0 for a, b in E) for x in range(10) for y in range(10))
    A = S(0, sum(a[0] * b[1] - a[1] * b[0] for a, b in E))
    P = F(0)                                        # a lower bound for the perimeter, exact if all lengths are integers
    for a, b in E:
        i, j = b[0] - a[0], b[1] - a[1]
        P += F(isqrt(4 * (i * i + i * j + j * j) * 10 ** 12), 10 ** 6)
    need(oler(A, P) >= inside, "Oler's inequality for a lattice polygon")
    tests += 1
print("   equality for the triangles and regular hexagons, m = 1 to 59; true for", tests, "random lattice polygons")

# ---------- Part 3: triangles ----------
print("3. Triangles")
K3 = S(0, 3)                                        # 3 sqrt3


def T(m):
    """Area of the equilateral triangle with side 2(m-1) + 2 sqrt3."""
    s = S(2 * (m - 1), 2)
    return s * s * S(0, F(1, 4))


for m in range(1, 301):
    n = m * (m + 1) // 2
    need(T(m) == S(6 * (m - 1), (m - 1) ** 2 + 3), "area of the triangle")
    p = 3 * (m - 1)
    need(lift(p * p) / K3 + R3 * p == S(0, 2 * (n - 1)), "the value p = 3(m-1)")
    need(S(0, 2 * (n - 1)) + S(2, -1) * p + K3 == T(m), "the last step")
    pts = [(2 * i + j, j) for j in range(m) for i in range(m - j)] if m < 12 else []
    for i, a in enumerate(pts):                     # the triangle holds the disks: bottom y = -1, slanted sides at distance 1
        need(all((a[0] - b[0]) ** 2 + 3 * (a[1] - b[1]) ** 2 >= 4 for b in pts[:i]), "two disks overlap")
    # corners of the triangle: left (-sqrt3, -1); side 2(m-1) + 2 sqrt3; distances of the centres from the three sides
    s = S(2 * (m - 1), 2)
    for x, j in pts:
        X, Y = S(x) + R3, S(1, j)                   # coordinates from the left corner
        need(Y >= 1 and (X * R3 - Y) / 2 >= 1 and ((s - X) * R3 - Y) / 2 >= 1, "a disk leaves the triangle")
    need(m >= 12 or len(pts) == n, "number of disks")
print("   formulas agree for m = 1 to 300; the disks are placed for m = 1 to 11")


def triangle(x, y, rho):
    """The triangle with inradius rho and with cotangents x, y of two half angles, corners and constant k = x + y + z."""
    z = (x + y) / (x * y - 1)
    B, C = (F(0), F(0)), (rho * (x + y), F(0))
    c = rho * (x + z)
    return (B, C, (c * (x * x - 1) / (x * x + 1), c * 2 * x / (x * x + 1))), x + y + z, (rho * (x + y), rho * (y + z), c)


cases = 0
closest = 9.0
for _ in range(400):
    x, y = F(rnd.randint(2, 60), rnd.randint(1, 20)), F(rnd.randint(2, 60), rnd.randint(1, 20))
    if x * y <= 1:
        continue
    k = triangle(x, y, F(1))[1]
    need(k * k >= 27, "cot + cot + cot >= 3 sqrt3")
    m = rnd.randint(2, 9)
    n = m * (m + 1) // 2
    lo, hi = F(0), F(40)
    for _ in range(14):                             # the smallest t allowed by Oler's inequality, from above
        mid = (lo + hi) / 2
        if oler(k * mid * mid, 2 * k * mid) >= n:
            hi = mid
        else:
            lo = mid
    for t in (hi, hi + F(rnd.randint(1, 50), 10)):
        (B, C, A), k, sides = triangle(x, y, 1 + t)
        need(lift(shoelace((B, C, A))) == k * (1 + t) ** 2 and sum(sides) == 2 * k * (1 + t), "area and perimeter")
        need(A[1] > 0 and (A[0] - C[0]) ** 2 + A[1] ** 2 == sides[1] ** 2, "third side")
        # the inner triangle has the inradius t, its corners lie at distance 1 from two sides
        inner, _, _ = triangle(x, y, t)
        shift = (x, F(1))                           # incentre (rho x, rho): moves by (x, 1) when rho grows by 1
        inner = [(q[0] + shift[0], q[1] + shift[1]) for q in inner]
        P3 = (B, C, A)
        for i in range(3):
            a, b = P3[i], P3[(i + 1) % 3]
            for j in (i, (i + 1) % 3):
                need(cross((b[0] - a[0], b[1] - a[1]), (inner[j][0] - a[0], inner[j][1] - a[1])) == sides[i], "inner triangle")
        area = lift(k * (1 + t) ** 2)
        need(area >= T(m) and lift(2 * k * (1 + t)) >= S(6 * (m - 1), 6), "a smaller triangle")
        cases, closest = cases + 1, min(closest, float(area) / float(T(m)))
print("   %d triangles of other shapes that satisfy Oler's inequality: area and perimeter always larger, least area ratio %.4f" % (cases, closest))

# ---------- Part 4: polygons with at most six sides ----------
print("4. Containers with at most six sides")
for m in range(1, 301):
    n = 3 * m * (m - 1) + 1
    P = 12 * (m - 1)
    need(F(P * P, 48) + F(P, 4) == n - 1, "the value P' = 12(m-1)")
    need(S(0, 2 * (n - 1)) + S(1, -half) * P + S(0, 2) == H(m), "the last step")
K6 = S(0, 2)
done = flat = 0
while done < 400:
    k = rnd.randint(3, 6)
    t = [F(rnd.randint(1, 30), rnd.randint(5, 30)) for _ in range(k - 1)]    # tangents of half the exterior angles
    normals, u, ok = [(F(1), F(0))], (F(1), F(0)), True
    re, im = F(1), F(0)
    for z in t:
        re, im = re - im * z, im + re * z
        ok = ok and im > 0
        c, s = (1 - z * z) / (1 + z * z), 2 * z / (1 + z * z)
        u = (u[0] * c - u[1] * s, u[0] * s + u[1] * c)
        normals.append(u)
    if not ok or re >= 0:
        continue
    t.append(-im / re)                              # the k half angles add up to 180 degrees
    kappa = sum(t)
    # side lengths of the inner polygon: k - 2 are free, some of them 0; the last two close the polygon
    ln = [F(rnd.choice((0, 1, 1)) * rnd.randint(1, 20), rnd.randint(1, 6)) for _ in range(k - 2)]
    sx, sy = sum(l * v[0] for l, v in zip(ln, normals)), sum(l * v[1] for l, v in zip(ln, normals))
    v, w = normals[k - 2], normals[k - 1]
    d = cross(v, w)
    ln += [(-sx * w[1] + sy * w[0]) / d, (-v[0] * sy + v[1] * sx) / d]
    if min(ln) < 0:
        continue
    need(sum(l * v[0] for l, v in zip(ln, normals)) == 0 == sum(l * v[1] for l, v in zip(ln, normals)), "closed polygon")
    corner = [(F(0), F(0))]
    for l, v in zip(ln[1:], normals[1:]):
        corner.append((corner[-1][0] - l * v[1], corner[-1][1] + l * v[0]))
    A, P = shoelace(corner), sum(ln)                # corner i lies on the sides i and i + 1
    h = [c[0] * v[0] + c[1] * v[1] + 1 for c, v in zip(corner, normals)]
    outer = [meet(normals[i], h[i], normals[(i + 1) % k], h[(i + 1) % k]) for i in range(k)]
    need(shoelace(outer) == A + P + kappa, "area A' + P' + sum of tangents")
    length = sum(-(outer[i][0] - outer[i - 1][0]) * normals[i][1] + (outer[i][1] - outer[i - 1][1]) * normals[i][0] for i in range(k))
    need(length == P + 2 * kappa, "perimeter P' + 2 sum of tangents")
    need(lift(kappa) >= K6 and lift(P * P) >= 4 * K6 * A, "sum of tangents >= 2 sqrt3, isoperimetric inequality")
    done, flat = done + 1, flat + (min(ln) == 0)
print("   formulas agree for m = 1 to 300, and for %d random polygons, %d of them with inner sides of length 0" % (done, flat))

# ---------- Part 5: seven disks and the perimeter ----------


def root_up(q, d=10 ** 12):
    """A fraction above sqrt(q), for a fraction q."""
    r = F(isqrt(q.numerator * d * d // q.denominator) + 1, d)
    need(r * r > q, "root")
    return r


r5 = 1 / root_up(F(1, 5))                           # below sqrt5
need(r5 * r5 < 5 < (r5 + F(1, 10 ** 9)) ** 2, "sqrt5")
need(10 - 2 * F(9, 4) > 4, "neighbours in the pentagon have a distance above 2")
p6 = 5 * root_up(10 - 2 * r5) + 8 * root_up(5 - 2 * r5) + F(4, 5) * root_up(25 - 10 * r5)
need(S(12, 4) > p6, "six disks in a hexagon of smaller perimeter")
print("5. Perimeter: six disks in a hexagon of perimeter below %.5f, seven need %.5f" % (float(p6) + 5e-6, float(S(12, 4))))
print("ALL TESTS PASS")

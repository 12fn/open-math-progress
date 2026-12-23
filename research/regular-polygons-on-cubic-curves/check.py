"""Checks for README.md. Standard library only. Exact fractions for the identities, floating point
numbers for corners of polygons. Stops with a message at the first failure.
A polynomial is a dictionary {(i, j): coefficient of x^i y^j}; exact complex numbers are pairs of fractions."""
import cmath
import random
import sys
from fractions import Fraction as Q
from math import cos, pi, sin, sqrt

rnd = random.Random(26)
MON = [(i, j) for i in range(4) for j in range(4 - i)]


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- polynomials ----------
def clean(P):
    return {m: a for m, a in P.items() if a != 0}


def add(P, R, s=1):
    T = dict(P)
    for m, a in R.items():
        T[m] = T.get(m, 0) + s * a
    return clean(T)


def scale(P, s):
    return clean({m: s * a for m, a in P.items()})


def mul(P, R):
    T = {}
    for (i, j), a in P.items():
        for (k, l), b in R.items():
            T[i + k, j + l] = T.get((i + k, j + l), 0) + a * b
    return clean(T)


def dx(P):
    return {(i - 1, j): i * a for (i, j), a in P.items() if i}


def dy(P):
    return {(i, j - 1): j * a for (i, j), a in P.items() if j}


def lap(P):
    return add(dx(dx(P)), dy(dy(P)))


def at(P, x, y):
    return sum(a * x ** i * y ** j for (i, j), a in P.items())


def d_w(P, sign=-1):
    """d/dw = (d/dx - i d/dy)/2 (sign -1), d/dw-bar (sign +1), for a pair P = (real part, imaginary part)"""
    (u, v), s, half = P, sign, Q(1, 2)
    return (scale(add(dx(u), dy(v), -s), half), scale(add(dx(v), dy(u), s), half))


def jets(F):
    """F_w, F_ww, h = F_{w w-bar}, p = F_{w w w-bar}, q = conjugate of F_www, straight from the definition"""
    f0 = (F, {})
    f1 = d_w(f0)
    f2, h = d_w(f1), d_w(f1, 1)
    www, p = d_w(f2), d_w(h)
    need(h[1] == {}, "h is not real")
    return f1, f2, h[0], p, (www[0], scale(www[1], -1))


def val(P, c):
    return complex(float(at(P[0], c.real, c.imag)), float(at(P[1], c.real, c.imag)))


def size(F):
    return max(abs(float(a)) for a in F.values())


def corners(c, z, n):
    return [c + z * cmath.exp(2j * pi * k / n) for k in range(n)]


def on_curve(F, c, z, n):
    return all(abs(at(F, v.real, v.imag)) < 1e-9 * size(F) * (1 + abs(v)) ** 3 for v in corners(c, z, n))


# ---------- 1. the splitting ----------
def blocks(F, c, z, n):
    """the left sides of (0) to (3), with the factors that make them the parts of the Fourier sum"""
    f1, f2, h, p, q = jets(F)
    zero, r2, zb = 0j, abs(z) ** 2, z.conjugate()
    B = [zero] * n
    B[0] = at(F, c.real, c.imag) + at(h, c.real, c.imag) * r2
    B[1] = (2 * val(f1, c) + val(p, c) * r2) * z / 2
    B[2] = val(f2, c) * z * z / 2
    cube = val(q, c) * zb ** 3 / 6
    B[-3 % n] += cube
    B[3 % n] += cube.conjugate()
    B[-1] = B[1].conjugate()
    B[n - 2] = B[2].conjugate()
    return B


def rand_c():
    return complex(rnd.gauss(0, 1), rnd.gauss(0, 1))


def rand_cubic():
    return {m: Q(rnd.randint(-9, 9) or 1, rnd.randint(1, 5)) for m in MON}


for n in range(5, 13):
    for _ in range(40):
        F, c, z = rand_cubic(), rand_c(), rand_c()
        v = [at(F, u.real, u.imag) for u in corners(c, z, n)]
        for j, b in enumerate(blocks(F, c, z, n)):
            s = sum(v[k] * cmath.exp(-2j * pi * j * k / n) for k in range(n)) / n
            need(abs(s - b) < 1e-9 * size(F) * (1 + abs(c) + abs(z)) ** 3, f"splitting, n = {n}, class {j}")
print("1. splitting (0) to (3): n = 5 to 12, 40 random cubics each: ok")

# ---------- 2. the cubic with exactly one pentagon ----------
x, y, one = {(1, 0): Q(1)}, {(0, 1): Q(1)}, {(0, 0): Q(1)}


def poly1(*a):
    """a[0] + a[1] x + a[2] x^2 + ..."""
    return clean({(i, 0): Q(t) for i, t in enumerate(a)})


F = add(mul(poly1(-1, 1), poly1(-3, 0, 4)), mul(y, y), -2)
f1, f2, h, p, q = jets(F)
need(p == ({(0, 0): 3}, {}) and q == ({(0, 0): 3}, {}), "example: p = q = 3")
need(f2 == (poly1(-1, 6), {}) and h == poly1(-3, 6), "example: F_ww = 6x - 1, h = 6x - 3")
need(scale(f1[1], 2) == {(0, 1): 4}, "example: the imaginary part of 2F_w is 4y")
r2 = scale(f1[0], Q(-2, 3))                    # (1) for y = 0: r^2
e = add(r2, mul(poly1(-1, 6), poly1(-1, 6)), -1)                   # (2): r^2 = (6x - 1)^2
need(scale(e, -3) == poly1(0, -44, 120), "example: 120x^2 - 44x = 0")
total = add(F, mul(h, r2))
need(at(total, Q(0), Q(0)) == 0 and at(r2, Q(0), Q(0)) == 1, "example: x = 0, r = 1 is a solution")
need(at(total, Q(11, 30), Q(0)) != 0, "example: x = 11/30 is no solution")
need(on_curve(F, 0j, 1 + 0j, 5), "example: the pentagon is on the cubic")
need(not on_curve(F, 0j, cmath.exp(0.01j), 5) and not on_curve(F, 0.01 + 0j, 1 + 0j, 5), "example: moved pentagon rejected")
print("2. (x - 1)(4x^2 - 3) - 2y^2: centre 0, radius 1 is the only solution: ok")

# ---------- 3. step 3: Laplacians; step 4: derivative along a line ----------
for _ in range(100):
    q1, q2 = rnd.randint(-9, 9), rnd.randint(1, 9)
    W = [(x, y), (x, scale(y, -1))]                                # w and its conjugate as pairs

    def cm(a, b):
        return (add(mul(a[0], b[0]), mul(a[1], b[1]), -1), add(mul(a[0], b[1]), mul(a[1], b[0])))
    w3, w2wb = cm(cm(W[0], W[0]), W[0]), cm(cm(W[0], W[0]), W[1])
    G = {m: Q(rnd.randint(-9, 9)) for m in MON if sum(m) < 3}
    F = add(add(add(scale(w3[0], Q(q1, 3)), scale(w3[1], Q(q2, 3))), w2wb[0]), G)   # p = 1, q = q1 + i q2
    f1, f2, h, p, q = jets(F)
    need(p == (one, {}) and q == ({(0, 0): q1} if q1 else {}, {(0, 0): q2}), "normal form p = 1")
    A = add(dx(F), scale(add(mul(f2[0], f2[0]), mul(f2[1], f2[1])), Q(9, q1 * q1 + q2 * q2)))
    LA = lap(A)
    need(lap(dy(F)) == {} and set(LA) == {(0, 0)} and LA[0, 0] >= 8, "Laplacians of F_y and A")
    need(add(h, x, -2).keys() <= {(0, 0)}, "h = 2x + constant")
    need(scale(f1[0], 2) == dx(F) and scale(f1[1], 2) == scale(dy(F), -1), "2F_w = F_x - iF_y")
print("3. step 3, F_y is harmonic and A is not: 100 random cubics with p = 1: ok")

# ---------- 4. LIST.md, the calculations of the list ----------
for _ in range(50):
    a, b, s = (Q(rnd.randint(-30, 30), rnd.randint(1, 7)) for _ in range(3))
    F = scale(poly1(b, -a, 0, 1), Q(4, 3))
    f1, f2, h, p, q = jets(F)
    need(p == (one, {}) and q == (one, {}) and h == poly1(0, 2) and f2 == (poly1(0, 2), {}), "F = 4/3 (x^3 - ax + b)")
    r2 = scale(f1[0], -2)
    need(scale(add(F, mul(h, r2)), Q(-3, 4)) == poly1(-b, -a, 0, 5), "5x^3 - ax - b = 0")
    # n = 5: r^2 = 36x^2 gives a = 30x^2, b = -25x^3 and the cubic (X + 5x)(X^2 - 5xX - 5x^2)
    need(at(scale(poly1(30 * s * s * 4, 0, -12), Q(1, 3)), s, Q(0)) == 36 * s * s, "a = 30x^2")
    need(mul(poly1(5 * s, 1), poly1(-5 * s * s, -5 * s, 1)) == poly1(-25 * s ** 3, -30 * s * s, 0, 1), "three roots")
    # F = x(alpha x^2 + beta y^2 + delta y + gamma), 3 alpha + beta = 4
    be, de, ga = a, b, s
    F = mul(x, clean({(2, 0): (4 - be) / 3, (0, 2): be, (0, 1): de, (0, 0): ga}))
    f1, f2, h, p, q = jets(F)
    need(p == (one, {}) and q == (clean({(0, 0): 1 - be}), {}) and h == poly1(0, 2), "q = 1 - beta")
    line = {m: t for m, t in f2[1].items() if m[0] == 0}
    need(line == clean({(0, 1): -be, (0, 0): -de / 2}) and all(m[0] for m in f2[0]), "F_ww on the line x = 0")
print("4. the calculations of the list, n = 5 and 6: ok")

# ---------- 5. the families ----------
g = (1 + sqrt(5)) / 2


def lines(*L):
    """product of a x + b y + c"""
    P = one
    for a, b, c in L:
        P = mul(P, clean({(1, 0): a, (0, 1): b, (0, 0): c}))
    return P


for _ in range(40):
    t, u, k = rnd.uniform(0, 7), rnd.uniform(-3, 3), rnd.uniform(0.2, 3)
    circle = {(2, 0): 1, (0, 2): 1, (0, 0): -1}
    C = mul(circle, lines((rnd.gauss(0, 1), rnd.gauss(0, 1), rnd.gauss(0, 1))))
    for n in range(5, 13):
        need(on_curve(C, 0j, cmath.exp(1j * t), n), "circle and line")
    P5 = poly1(-25, -30, 0, 1)
    need(on_curve(P5, 1 + 1j * u, -6 + 0j, 5) and not on_curve(P5, 1.01 + 1j * u, -6 + 0j, 5), "parallel lines, n = 5")
    P6 = poly1(0, -3, 0, 4)
    need(on_curve(P6, 1j * u, 1j, 6) and not on_curve(P6, 1j * u, 1 + 0j, 6), "parallel lines, n = 6")
    S6 = {(3, 0): 1, (1, 2): -3}
    need(on_curve(S6, 0j, k * 1j, 6) and not on_curve(S6, 0j, k + 0j, 6), "concurrent lines, n = 6")
    for s in (1, -1):
        be = (-7 + s * 3 * sqrt(5)) / 2
        need(abs(-be - g ** (-4 * s)) < 1e-12, "beta = -phi^(+-4)")
        S5 = {(3, 0): (4 - be) / 3, (1, 2): be}
        r = sqrt(-be) * k
        need(on_curve(S5, 1j * k, 1j * r, 5) and not on_curve(S5, 1j * k, -1j * r, 5), "concurrent lines, n = 5")
        slope = tuple(abs(v.real / v.imag) for v in corners(1j * k, 1j * r, 5)[1:])
        ang = pi / 10 if s > 0 else 3 * pi / 10
        need(all(abs(v - sin(ang) / cos(ang)) < 1e-9 for v in slope), "angles 18 and 54 degrees")
print("5. circle and line (n = 5 to 12), parallel and concurrent lines (n = 5, 6): ok")
print("6. moved or turned polygons are rejected: ok")

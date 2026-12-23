"""Tests for the arch length of the elliptic cycloid. Needs mpmath. One thread, some seconds.

The ellipse is C(t) = (a sin t, -b cos t), written as the complex number a sin t - i b cos t.
The drawing point is P = C(s). The ellipse rolls on the real axis, t is the contact point.
"""
import cmath
import math
import random
import sys

from mpmath import (acos, acosh, conj, cos, expj, inf, linspace, mp, mpc, mpf, nstr, pi, quad, re, im, sin, sqrt)

mp.dps = 30
random.seed(12476)
EPS = mpf(10) ** -20


def need(ok, words):
    if not ok:
        print("FAILED:", words)
        sys.exit(1)


def close(x, y, words, eps=EPS):
    need(abs(x - y) <= eps * (1 + abs(x)), f"{words}: {nstr(x, 25)} and {nstr(y, 25)}")


# --- the length from the motion itself -------------------------------------------------
def speed(t, s, a, b):
    """Speed of P. Position: (length rolled) + (P - C)/e, e = unit tangent. Plain product rule."""
    P = mpc(a * sin(s), -b * cos(s))
    C, C1, C2 = mpc(a * sin(t), -b * cos(t)), mpc(a * cos(t), b * sin(t)), mpc(-a * sin(t), b * cos(t))
    v = abs(C1)
    e = C1 / v
    e1 = C2 / v - C1 * re(conj(C1) * C2) / v ** 3
    return abs(v - C1 / e - (P - C) * e1 / e ** 2)


def from_motion(s, a, b):
    cuts = sorted([s, s + pi / 4, s + 7 * pi / 4, s + 2 * pi] + [k * pi / 2 for k in range(9) if s < k * pi / 2 < s + 2 * pi])
    return quad(lambda t: speed(t, s, a, b), cuts, method="gauss-legendre")


def place(t, rolled, s, a, b):
    """Position of P in ordinary floating point numbers."""
    P, C, C1 = complex(a * math.sin(s), -b * math.cos(s)), complex(a * math.sin(t), -b * math.cos(t)), complex(a * math.cos(t), b * math.sin(t))
    return rolled + (P - C) * abs(C1) / C1


def polygon(s, a, b, n):
    """Length of a polygon with n corners on the arch. No derivative of the position is used."""
    v = lambda t: math.hypot(a * math.cos(t), b * math.sin(t))
    h, rolled, total, old = 2 * math.pi / n, 0.0, 0.0, None
    old = place(s, 0.0, s, a, b)
    for k in range(n):
        t = s + k * h
        rolled += h * (v(t) + 4 * v(t + h / 2) + v(t + h)) / 6
        new = place(t + h, rolled, s, a, b)
        total += abs(new - old)
        old = new
    return total


# --- the formulas of the page ----------------------------------------------------------
def coeff(s, a, b):
    c2 = b * b - a * a
    return (a * cos(s)) ** 2 + (b * sin(s)) ** 2, c2 * sin(s) * cos(s), (a * sin(s)) ** 2 + (b * cos(s)) ** 2


def q(u, s, a, b):
    A, B, C = coeff(s, a, b)
    return A * u * u + 2 * B * u + C


def D(u, s, a, b):
    return (a * (1 + u * u)) ** 2 + (b * b - a * a) * (2 * u * cos(s) + (u * u - 1) * sin(s)) ** 2


def theorem1(s, a, b):
    f = lambda u: 4 * a * b * sqrt(q(u, s, a, b)) / D(u, s, a, b)
    return quad(f, [-inf, -8, -2, -1, 0, 1, 2, 8, inf])


def parts(s, a, b):
    c = sqrt(b * b - a * a)
    z = c * mpc(cos(s) / b, sin(s) / a)
    S = a * a + b * b + (a * sin(s)) ** 2 + (b * cos(s)) ** 2
    d = 2 / c * mpc(b ** 3 * cos(s), -a ** 3 * sin(s))
    return c, z, sqrt(S + d), sqrt(S - d)


def theorem2(s, a, b):
    c, z, wp, wm = parts(s, a, b)
    return 2 * re(wp * acos(1 - z) + wm * acos(1 + z))


def long_axis(a, b):
    c = sqrt(b * b - a * a)
    return 2 * (b + c) * sqrt((2 * b - c) / c) * acos(1 - c / b) + 2 * (b - c) * sqrt((2 * b + c) / c) * acosh(1 + c / b)


def short_axis(a, b):
    c = sqrt(b * b - a * a)
    return 4 * re(sqrt(mpc(2 * a * a + b * b, -2 * a ** 3 / c)) * acos(mpc(1, -c / a)))


# --- the tests -------------------------------------------------------------------------
def rnd(lo, hi):
    return mpf(random.randint(1, 10 ** 6 - 1)) / 10 ** 6 * (mpf(hi) - mpf(lo)) + mpf(lo)


def test_lengths():
    cases = [(mpf(j) * pi / 8, mpf(1), mpf(m) / 10) for j in range(1, 8) for m in (11, 15, 20, 40)]
    cases += [(rnd(0, pi), rnd("0.2", 3), None) for _ in range(20)]
    cases = [(s, a, b or a * rnd(1, 5)) for s, a, b in cases]
    cases += [(mpf(1), mpf(1), 1 + mpf(10) ** -4), (mpf(2), mpf(1), mpf(12)), (mpf(10) ** -4, mpf(1), mpf(2)), (pi - mpf(10) ** -4, mpf(1), mpf(3))]
    for s, a, b in cases:
        name = f"s = {nstr(s, 6)}, a = {nstr(a, 6)}, b = {nstr(b, 6)}"
        L = from_motion(s, a, b)
        close(L, theorem1(s, a, b), "Theorem 1, " + name)
        close(L, theorem2(s, a, b), "Theorem 2, " + name)
    print(f"1. Length from the rolling motion = Theorem 1 = Theorem 2 for {len(cases)} choices of (s, a, b), error below 1e-20")
    for m in (11, 15, 20, 40, 100):
        a, b = mpf(1), mpf(m) / 10
        L = from_motion(mpf(0), a, b)
        close(L, theorem1(mpf(0), a, b), "Theorem 1, s = 0")
        close(L, long_axis(a, b), "formula for s = 0")
        close(from_motion(pi / 2, a, b), short_axis(a, b), "formula for s = pi/2")
        close(from_motion(1 + pi, a, b), theorem2(mpf(1), a, b), "period pi")
    for s in (0, 1, 2):
        close(from_motion(mpf(s), mpf(3), mpf(3)), 24, "circle, motion")
        close(theorem1(mpf(s), mpf(3), mpf(3)), 24, "circle, Theorem 1")
    print("   s = 0, s = pi/2, s + pi and the circle (8r): agree")
    for s, a, b in ((0.0, 1.0, 2.0), (0.7, 1.0, 2.0), (2.5, 1.0, 1.4)):
        p1, p2 = polygon(s, a, b, 4000), polygon(s, a, b, 8000)
        close(theorem1(mpf(s), mpf(a), mpf(b)), mpf((4 * p2 - p1) / 3), "polygon on the arch", mpf(10) ** -9)
    print("   polygons with 4000 and 8000 corners on the arch: agree to 9 digits")


def test_parabola():
    for _ in range(300):
        s, a, t = rnd(0, pi), rnd("0.2", 3), rnd("0.05", "6.2")
        b = a * rnd(1, 5)
        t += s
        u = cos((t - s) / 2) / sin((t - s) / 2)
        P, C, C1 = mpc(a * sin(s), -b * cos(s)), mpc(a * sin(t), -b * cos(t)), mpc(a * cos(t), b * sin(t))
        dot = lambda x, y: re(conj(x) * y)
        X = mpc(b * (2 * u * cos(s) + (u * u - 1) * sin(s)), -a * ((u * u - 1) * cos(s) - 2 * u * sin(s))) / (2 * a * b)
        X1 = mpc(b * (cos(s) + u * sin(s)), a * (sin(s) - u * cos(s))) / (a * b)
        close(dot(X, C - P), 1, "X(u) belongs to the tangent line")
        close(dot(X, C1), 0, "X(u) is normal to the tangent line", mpf(10) ** -18)
        close(abs(X1) ** 2, q(u, s, a, b) / (a * b) ** 2, "|X'|^2")
        close(abs(X) ** 2, D(u, s, a, b) / (2 * a * b) ** 2, "|X|^2")
        close(abs(C - P), 2 * sqrt(q(u, s, a, b)) / (1 + u * u), "|PC|")
        close(speed(t, s, a, b), abs(C - P) * a * b / abs(C1) ** 2, "speed = |PC| times turning speed")
    for s, a, b in ((0.0, 1.0, 2.0), (0.7, 1.0, 2.0)):
        P = complex(a * math.sin(s), -b * math.cos(s))

        def foot(t):
            C, n = complex(a * math.sin(t), -b * math.cos(t)), complex(b * math.sin(t), -a * math.cos(t))
            n /= abs(n)
            return ((C - P) * n.conjugate()).real * n
        curve = lambda n: sum(abs(foot(s + 2 * math.pi * (k + 1) / n) - foot(s + 2 * math.pi * k / n)) for k in range(n))
        close(theorem1(mpf(s), mpf(a), mpf(b)), mpf((4 * curve(8000) - curve(4000)) / 3), "length of the curve of feet", mpf(10) ** -9)
    print("2. The parabola X(u), |PC|, the speed of P: 300 random cases; the curve of the feet F has the length of the arch")


def test_steps():
    for _ in range(300):
        s, a = rnd(0, pi), rnd("0.2", 3)
        b = a * rnd("1.01", 5)
        c, z, wp, wm = parts(s, a, b)
        A, B, C = coeff(s, a, b)
        close(A * C - B * B, (a * b) ** 2, "AC - B^2")
        for e, w in ((1, wp), (-1, wm)):
            r = 1j * (b - e * c * cos(s)) / (a + e * 1j * c * sin(s))
            psi = acos(1 - e * z)
            need(im(r) > 0 and 0 < re(psi) < pi / 2, "place of r and psi")
            close(D(r, s, a, b), 0, "D(r) = 0", mpf(10) ** -18)
            close((A * r + B) / (a * b), 1j * (1 - e * z), "sinh(zeta)")
            h = mpf(10) ** -10
            close((D(r + h, s, a, b) - D(r - h, s, a, b)) / (2 * h), 4j * a * b * (1 + r * r), "D'(r)", mpf(10) ** -14)
            close(2 * a * b * sin(psi) / (sqrt(A) * (1 + r * r)), w, "w with positive real part", mpf(10) ** -18)
    print("3. The main identities in the proof of Theorem 2: 300 random cases")


def test_controls():
    s, a, b = mpf("0.7"), mpf(1), mpf(2)
    L = from_motion(s, a, b)
    c, z, wp, wm = parts(s, a, b)
    wrong = [2 * re(wp * acos(1 - z) - wm * acos(1 + z)), 2 * re(wp * acos(1 + z) + wm * acos(1 - z)),
             2 * re(conj(wp) * acos(1 - z) + conj(wm) * acos(1 + z)), theorem2(s + mpf(10) ** -12, a, b)]
    for x in wrong:
        need(abs(x - L) > EPS * (1 + L), "a wrong formula was not noticed")
    print(f"4. Controls: {len(wrong)} wrong formulas are noticed")


def table():
    print("5. Arch lengths for a = 1 (the circle b = 1 gives 8)")
    print("   s           b = 1.2           b = 2             b = 5")
    for name, s in (("0", mpf(0)), ("pi/4", pi / 4), ("pi/2", pi / 2), ("3 pi/4", 3 * pi / 4)):
        row = [long_axis(mpf(1), b) if s == 0 else theorem2(s, mpf(1), b) for b in (mpf(6) / 5, mpf(2), mpf(5))]
        print(f"   {name:<8}" + "".join(f"{nstr(x, 13, strip_zeros=False):>18}" for x in row))


test_lengths()
test_parabola()
test_steps()
test_controls()
table()
print("ALL TESTS PASS")

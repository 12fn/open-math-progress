"""Every step of the proof of Theorem 1, tested with many digits on the side ray and on other rays (tests, not proof).
The polygons have 3 to 24 corners, the exponents run from 1/100 to 40."""
import random

from mpmath import cos, cosh, diff, exp, fsum, log, mp, mpf, pi, quad, rf

from common import A, E, N, Q, W, Wt, Wthth, angles, side

mp.dps = 60
random.seed(5)
count = 0


def check(ok, *info):
    global count
    count += 1
    assert ok, info


def near(x, y, digits=25):
    return abs(x - y) <= mpf(10) ** -digits * (1 + abs(x) + abs(y))


for n in (3, 4, 5, 6, 7, 9, 12, 24):
    mp.dps = 60 + 3 * n
    c = cos(pi / n)
    for b in map(mpf, ("0.01", "0.3", "0.5", "1", "2.7", "9", "40")):
        for _ in range(2):
            t, th = mpf(random.uniform(-3, -0.02)), mpf(random.uniform(0, 7))
            r = exp(t)
            q1 = exp(b * t) * (Wt(n, b, t, th) - b * W(n, b, t, th)) / (2 * b)
            e1 = exp(-b * t) * (Wt(n, b, t, th) + b * W(n, b, t, th)) / (2 * b)
            check(near(q1, Q(n, b, r, th)), "Q from W", n, b)
            check(near(e1, E(n, b, r, th)), "E from W", n, b)
            check(near(Q(n, b, 1 / r, th), -E(n, b, r, th)), "inversion", n, b)
            dq = diff(lambda s: Q(n, b, exp(s), th), t, h=mpf(10) ** -20)
            check(near(dq, exp(b * t) * N(n, b, t, th) / (2 * b), 12), "derivative of Q", n, b)
            check(A(n, b, t, th) > 0, "A > 0", n, b)
            u = fsum((1 + r * r - 2 * r * cos(a)) ** (-b) for a in angles(n, th))
            check(near(e1 - r ** (-2 * b) * q1, u), "E - r^(-2b) Q = U", n, b)
        th = side(n)
        gaps = [c - cos(a) for a in angles(n, th)]
        B = lambda y: fsum((c - d) * (1 + y * d) ** (-b - 1) for d in gaps)
        last = None
        signs = []
        for k in range(1, 81):
            t = -mpf(6) * (80 - k) / 80 if k < 80 else mpf(0)
            y = 1 / (cosh(t) - c)
            L = Wthth(n, b, t, th) / A(n, b, t, th)
            check(near(A(n, b, t, th), 2 ** (-b - 1) * y ** (b + 1) * B(y)), "A and B", n, b)
            if last:
                check(L > last[0], "L increases", n, b, k)
                check(0 < B(y) / y < last[1], "B(y)/y decreases", n, b, k)
            last = (L, B(y) / y)
            signs.append(4 * b * b > L)
        check(sum(x != y for x, y in zip(signs, signs[1:])) <= 1 and not signs[-1], "one sign change", n, b)
        check(N(n, b, log(c), th) < 0, "the bracket is negative at the side midpoint", n, b)
        corner = [N(n, b, mpf(-6) * k / 20, mpf(0)) for k in range(1, 21)]
        check(min(corner) > 0, "corner ray", n, b)

# the integral (7) for the curvature against direct differentiation, one, two and three distant charges
mp.dps = 15
for n in (3, 4, 5):
    c = cos(pi / n)
    gaps = sorted(d for d in (c - cos(a) for a in angles(n, side(n))) if d > 1e-9)
    for b in (mpf("0.5"), mpf("1.7")):
        for t in (mpf(-1), mpf("-0.2")):
            y = 1 / (cosh(t) - c)
            if n == 3:
                J = quad(lambda v: (1 - v / y) * (1 + gaps[0] * v) ** (-b - n), [0, y])
            elif n == 4:    # both gaps are equal: only the sum v matters
                J = quad(lambda v: v * (1 - v / y) * (1 + gaps[0] * v) ** (-b - n), [0, y])
            else:           # two equal gaps and one larger one
                J = quad(lambda v: quad(lambda w: v * (1 - (v + w) / y) * (1 + gaps[0] * v + gaps[2] * w) ** (-b - n), [0, y - v]), [0, y])
            value = n * n * rf(b, n) * mpf(2) ** (1 - n - b) * y ** (b + 2) * J
            check(near(value, Wthth(n, b, t, side(n)), 8), "integral for the curvature", n, b, t)
print("steps.py: all", count, "tests passed")

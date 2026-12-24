"""The identities of the paper, with exact fractions at random points.  Standard library only.  The numbers are those of the paper."""
import random
import sys
from fractions import Fraction as Q

random.seed(20161223)


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + what)


def rnd(zero=0.2):
    return Q(0) if random.random() < zero else Q(random.randint(1, 60), random.randint(1, 60))


def f(p, u, v):
    a, b, g, A, B, C = p
    return u * (B + C * u + A * v) / (b + g * u + a * v)


POINTS = 3000
for _ in range(POINTS):
    a, u, v, l, h, r, w = (rnd(0) for _ in range(7))
    b, g, A, B, C = (rnd() for _ in range(5))
    if B + C + A == 0:
        continue
    p = (a, b, g, A, B, C)
    S, K, s1, s2 = (A + C) - (a + g), b - B, C - g, A - a
    N, D = B + C * u + A * v, b + g * u + a * v
    x, y, z = 1 / u, 1 / v, f(p, u, v)
    need(z == u * N / D and 1 / z == (a * x + b * x * y + g * y) * x / (A * x + B * x * y + C * y), "(2) the equation for u = 1/x")
    need(z - u == u * (s1 * u + s2 * v - K) / D and S == s1 + s2, "(3)")
    P, R = l, h
    first, second = P * (b + g * R + a * P) - R * (B + C * R + A * P), R * (b + g * P + a * R) - P * (B + C * P + A * R)
    need(first - second == (P - R) * ((b + B) + (a + C) * (P + R)), "Lemma 1, period two")
    need((A * D - a * N) == (A * b - a * B) + (A * g - a * C) * u, "(5), sign of df/dv")
    need(C * D - g * N == (C * b - g * B) + (C * a - g * A) * v, "Theorem 1, p < 1")
    need(B * D - b * N == (B * g - b * C) * u + (B * a - b * A) * v, "Theorem 1, p + q < 1")
    pp, q = 1 + C * u / N - g * u / D, A * v / N - a * v / D
    need(pp + q == (C * u + A * v) / N + b / D and pp == C * u / N + (b + a * v) / D, "(4), p and p + q")
    if S * K > 0:
        e = K / S
        D0 = b + (a + g) * e
        need(D0 == B + (A + C) * e and f(p, e, e) == e, "the equilibrium")
        p0, q0 = 1 + s1 * e / D0, s2 * e / D0
        need(1 - p0 - q0 == -K / D0 and 1 + p0 - q0 == (b + B + 2 * (a + C) * e) / D0 and 1 + q0 == (b + (g + A) * e) / D0, "local stability")
    # Theorem 3 (iii)
    phi = lambda m, n: B * m - b * n + C * m * m + (A - g) * m * n - a * n * n
    need(z - v == phi(u, v) / D, "f(u, v) - v")
    need(phi(l, h) == -h * (K - s1 * h - s2 * l) + (l - h) * (B + C * l + (a + C - g) * h), "falling highs")
    need(phi(h, l) == l * (s1 * l + s2 * h - K) + (h - l) * (B + C * h + (a + C - g) * l), "rising lows")
    # Theorem 5
    E = g * r + a + b * w
    r1 = (C * r + A + B * w) / E
    need((r * r1 - 1) * E == (r - 1) * (C * r + a) + S * r + (B * r - b) * w, "(6)")
    need((r1 - 1) * E == s1 * r + s2 - K * w, "(7)")
    need(((C * r + A) / (g * r + a) - r) * (g * r + a) == (1 - r) * (g * r + A) + S * r, "phi(r) - r")
    # Open Problem 17.2: al, A1 > 0 are two more parameters
    al, A1, t = l, h, u
    fc = lambda m, n: (al + m * n + n) / (A1 + n)
    need(fc(t, t) - t == (al + (1 - A1) * t) / (A1 + t) and t + 1 - fc(t, v) == (A1 * (t + 1) - al) / (A1 + v), "Open Problem 17.2")

# #14 with alpha = B = 1: u_{n+1} = c (1 + u_n)
for _ in range(200):
    x1, x0 = rnd(0), rnd(0)
    c = x1 / (x0 * (1 + x1))
    x2 = (x0 + x0 * x1) * x0 / (x0 * x1 + x1)
    need(1 / x2 == c * (1 + 1 / x0) and x1 / (x0 * (1 + x1)) == x0 / (x2 * (1 + x0)), "#14, invariant")

# the example for Theorem 3 (ii): #10 with alpha = 1, A = 2; roots (2 +- sqrt 7)/3
e, D0 = Q(1, 2), Q(3, 2)
need(1 + e / D0 == Q(4, 3) and e / D0 == Q(1, 3) and Q(4, 3) == 2 * Q(2, 3) and Q(4 - 7, 9) == -Q(1, 3), "example #10")

# the first steps of the opening example
x, y = Q(100), Q(2)
steps = []
for _ in range(6):
    x, y = (2000 * x + y) * x / (x * y + 200 * y), x
    steps.append(x)
need(steps[0] == Q(100001, 3), "opening example")
print("identities (2) to (7), Lemma 1, Theorems 1, 3 and 5, Open Problem 17.2, #14, example #10: hold at", POINTS, "random points")
print("opening example, x_1 to x_6:", " ".join(f"{float(t):.6g}" for t in steps))

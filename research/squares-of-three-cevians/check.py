"""Checks for README.md. Fractions, and 50 digits for square roots. Standard library only.
Stops with a message at the first failure. Tests, not a proof."""
import random
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50
rnd = random.Random(2026)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def sq(X, Y):
    return (X[0] - Y[0]) ** 2 + (X[1] - Y[1]) ** 2


def cross(X, Y, Z):
    return (Y[0] - X[0]) * (Z[1] - X[1]) - (Y[1] - X[1]) * (Z[0] - X[0])


def foot(X, P, U, V):
    """The point where the line XP meets the side UV."""
    s, t = cross(X, P, U), cross(X, P, V)
    need(s * t < 0, "the cevian ends inside the side")
    return tuple((u * t - v * s) / (t - s) for u, v in zip(U, V))


def cevians(A, B, C, P):
    return sq(A, foot(A, P, B, C)), sq(B, foot(B, P, C, A)), sq(C, foot(C, P, A, B))


def area(A, B, C):
    return abs(cross(A, B, C)) / 2


# ---------- 1. the example ----------
A, B, C, P = (F(0), F(5)), (F(-6), F(0)), (F(6), F(0)), (F(0), F(49, 10))
need(foot(B, P, C, A) == (F(2, 33), F(490, 99)), "example: the point E")
three, K = cevians(A, B, C, P), area(A, B, C)
need(three == (25, F(600100, 9801), F(600100, 9801)) and K == 30, "example: the squares of the cevians and the area")
q = sum(three) / K
need(q == F(289045, 58806) and 24 < q * q < F(49, 2), "example: between 2 sqrt 6 and 7 sqrt 2 / 2")
need(2 * 289045 ** 2 == 167094024050 and 49 * 58806 ** 2 == 169449136164, "example: the squares in the text")
print("1. Example: x/K = %s = %.4f, 7 sqrt 2/2 = %.4f, 2 sqrt 6 = %.4f" % (q, q, 7 * 2 ** 0.5 / 2, 2 * 6 ** 0.5))

# ---------- 2. every step of the proof, and the bound, on random triangles with random points ----------
for i in range(4000):
    while True:
        A, B, C = [(F(rnd.randint(-30, 30)), F(rnd.randint(-30, 30))) for _ in range(3)]
        if cross(A, B, C):
            break
    size = 10 ** (i % 4)                                             # many points close to a corner
    u, v, w = F(rnd.randint(1, 20 * size)), F(rnd.randint(1, 20)), F(rnd.randint(1, 20))
    P = tuple((u * a + v * b + w * c) / (u + v + w) for a, b, c in zip(A, B, C))
    a2, b2, c2, K = sq(B, C), sq(C, A), sq(A, B), area(A, B, C)
    x = sum(cevians(A, B, C, P))
    p, q, r = w / (v + w) - F(1, 2), u / (w + u) - F(1, 2), v / (u + v) - F(1, 2)
    D1, E1, F1 = foot(A, P, B, C), foot(B, P, C, A), foot(C, P, A, B)
    need(sq(B, D1) == (F(1, 2) + p) ** 2 * a2 and sq(C, E1) == (F(1, 2) + q) ** 2 * b2 and sq(A, F1) == (F(1, 2) + r) ** 2 * c2, "p, q, r")
    need(p + q + r == -4 * p * q * r, "Ceva")
    al, be, ga = F(3, 4) + p * p + r - q, F(3, 4) + q * q + p - r, F(3, 4) + r * r + q - p
    need(x == al * a2 + be * b2 + ga * c2, "Step 1: x")
    need(al + ga == 1 + (F(1, 2) + r) ** 2 + (F(1, 2) - p) ** 2 and be + ga == 1 + (F(1, 2) + q) ** 2 + (F(1, 2) - r) ** 2, "Step 2: positive sums")
    Q = al * be + be * ga + ga * al
    e, E, V = p * q * r, p * q + q * r + r * p, (p - q) * (q - r) * (r - p)
    M = F(3, 16) + 16 * e * e + E * E
    need(Q == F(3, 2) + M - V, "Step 3: Q")
    need(V * V == 16 * e * e * E * E - 4 * E ** 3 + 256 * e ** 4 - 72 * E * e * e - 27 * e * e, "Step 3: V^2")
    need(M * M - V * V == (4 * E + 1) * (64 * E ** 3 + 240 * E * E - 36 * E + 9) / 256 + e * e * (16 * E * E + 72 * E + 33), "Step 3: M^2 - V^2")
    need((1 + 4 * E) * (1 + 4 * p * q) == (1 - 4 * p * p) * (1 - 4 * q * q) and E > F(-1, 4), "Step 3: 1 + 4E")
    need(M > abs(V) and Q > F(3, 2), "Step 3: Q > 3/2")
    N = (u ** 4 * (v - w) ** 2 + v ** 4 * (w - u) ** 2 + w ** 4 * (u - v) ** 2 + 2 * ((u * v) ** 3 + (v * w) ** 3 + (w * u) ** 3)
         + 2 * u * v * w * (u * u * (v + w) + v * v * (w + u) + w * w * (u + v)) + 6 * (u * v * w) ** 2)
    need(Q - F(3, 2) == N / (2 * ((u + v) * (v + w) * (w + u)) ** 2), "second formula for Q")
    need(x * x >= 16 * Q * K * K and x * x > 24 * K * K, "the bound")
print("2. 4000 random triangles and points, in fractions: every step of the proof, and x > 2 sqrt 6 K")

# ---------- 3. best possible ----------
h, out = (D(2) / 3).sqrt(), []
for k in (1, 2, 4, 8, 16):
    A, B, C, P = (D(0), h), (D(-1), D(0)), (D(1), D(0)), (D(0), h * (1 - D(10) ** -k))
    out.append(sum(cevians(A, B, C, P)) / area(A, B, C) - 2 * D(6).sqrt())
need(all(z > 0 for z in out) and all(z < 10 * D(10) ** -k for z, k in zip(out, (1, 2, 4, 8, 16))), "best possible")
print("3. Base 2, height sqrt(2/3), P near the top: x/K - 2 sqrt 6 = " + ", ".join("%.1e" % z for z in out))

# ---------- 4. the example of the paper (Figure 5) ----------
a, b, c = D(3), D(105) / 32, D(39) / 8
s = (a + b + c) / 2
ratio = (D("3.29496") ** 2 + D("3.01143") ** 2 + D("1.98276") ** 2) / (s * (s - a) * (s - b) * (s - c)).sqrt()
need(abs(ratio - D("4.95030")) < D("0.0001") and ratio > 7 * D(2).sqrt() / 2, "the example of the paper")
print("4. The example of the paper: x/K = %.4f" % ratio)
print("ALL TESTS PASS")

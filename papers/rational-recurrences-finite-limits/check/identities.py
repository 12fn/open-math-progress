"""The identities of the paper, with exact fractions at random points. Logarithms are treated as unknowns:
the rational part and the coefficient of every logarithm are compared separately."""
import random
from collections import Counter
from fractions import Fraction as F

from recurrence import f, rand

r = random.Random(1)
N = 4000

# Lemma 4: the two equations of a period-two solution, combined
for _ in range(N):
    al, be, ga, A, B, C = (rand(r, 0.2) for _ in range(6))
    p, q = rand(r), rand(r)
    first = p * (A + B * p * q + C * p) - (al + be * p * q + ga * p)
    second = q * (A + B * p * q + C * q) - (al + be * p * q + ga * q)
    assert q * first - p * second == (p - q) * (C * p * q + al + be * p * q)
print("Lemma 4: period-two identity,", N, "points")

# Theorem 1: the change of V for beta = 0
for _ in range(N):
    al, ga, A, B, C = rand(r), rand(r, 0.3), rand(r, 0.3), rand(r), rand(r, 0.3)
    x, y = rand(r), rand(r)
    z = f((al, 0, ga, A, B, C), x, y)
    t = z / y
    V = lambda x, y: B * x * y + C * (x + y) + al * (1 / x + 1 / y)
    assert V(z, x) - V(x, y) == A * (1 - t) + ga * (1 - 1 / t)     # and (A - gamma) ln t = A ln t - gamma ln t
print("Theorem 1: change of V,", N, "points")

# beta > 0, B = 1
seen = Counter()
for _ in range(N):
    al, b, ga, A, C = rand(r, 0.2), rand(r), rand(r, 0.2), rand(r, 0.2), rand(r, 0.2)
    a, c = al - b * A, ga - b * C
    x, y = rand(r), rand(r)
    D = A + x * y + C * y
    z = f((al, b, ga, A, 1, C), x, y)
    Q = lambda s: C * s * s + (A - ga) * s - al
    E = lambda x: a * x + al * C - ga * A
    assert z - b == (a + c * y) / D
    assert z - y == -(x * y * (y - b) + Q(y)) / D
    assert b * Q(y) == (b * C * y + al) * (y - b) - (a + b * c) * y
    assert x * y * (z - b) == al + ga * y - A * z - C * y * z
    assert al - A * z == y * E(x) / D
    x2, y2 = rand(r), rand(r)
    D2 = A + x2 * y + C * y
    assert f((al, b, ga, A, 1, C), x2, y) - z == (x - x2) * y * (a + c * y) / (D * D2)
    D3 = A + x * y2 + C * y2
    assert f((al, b, ga, A, 1, C), x, y2) - z == (y - y2) * E(x) / (D * D3)
    seen[(a > 0) - (a < 0), (c > 0) - (c < 0)] += 1
print("Section 4: basic identities,", N, "points, signs of (a', c'):", " ".join(f"{k[0]:+d}{k[1]:+d}:{v}" for k, v in sorted(seen.items())))

# Case I: the change of V, rational part and coefficients of ln t, ln u, ln w
done = 0
for _ in range(N):
    b, C, A = rand(r), rand(r, 0.3), rand(r, 0.3)
    a, c = rand(r, 0.3), rand(r, 0.3)
    if a == c == 0:
        continue
    al, ga = a + b * A, c + b * C
    x, y = b + rand(r), b + rand(r)
    z = f((al, b, ga, A, 1, C), x, y)
    t, u = z / y, (z - b) / (y - b)
    w = t / u
    assert z * x - x * y + C * (z - y) == A * (1 - t) + c * (1 - 1 / u) + a / b * (1 - w)
    # V has A ln s - c' ln(s - b) + (a'/b)(ln s - ln(s - b)); so ln t: A + a'/b, ln u: -c' - a'/b, and ln w = ln t - ln u
    assert A + a / b == al / b
    for one, k in ((t, A), (u, c), (w, a / b)):
        assert one > 0 and k >= 0
    assert (z == y) == (u == 1) == (w == 1)
    done += 1
print("Case I: change of V,", done, "points")

# the two subtractions of Lemma 8
for _ in range(N):
    al, b, ga, A, C, I, S = rand(r), rand(r), rand(r), rand(r), rand(r), rand(r), rand(r)
    n = lambda x, y: al + b * x * y + ga * y
    d = lambda x, y: A + x * y + C * y
    assert (S * d(S, I) - n(S, I)) - (I * d(I, S) - n(I, S)) == (S - I) * (A + S * I + ga)
    assert (S * d(I, I) - n(I, I)) - (I * d(I, S) - n(I, S)) == (S - I) * (A + b * I + ga)
print("Lemma 8: subtractions,", N, "points")

# Case IV
done = 0
for _ in range(N):
    b, C, A = rand(r), rand(r), rand(r, 0.3)
    ga = b * C * F(r.randint(0, 20), 21)
    g = b * C - ga
    a = rand(r)
    al, y0 = a + b * A, a / g
    k = C + A / y0
    x, y, s = rand(r), rand(r), rand(r)
    if s == b or s == y0 or y == b or y == y0:
        continue
    X = x + k
    tau = lambda s: 1 - s / y0
    m = lambda s: (al - A * s) / a
    P = lambda s: a * tau(s) / (s * (s - b))
    D = A + x * y + C * y
    z = f((al, b, ga, A, 1, C), x, y)
    Fy = a * X / D ** 2                                             # |f_y|
    Q = lambda s: C * s * s + (A - ga) * s - al
    assert D == A * tau(y) + X * y and z - b == a * tau(y) / D and m(z) == X * y / D
    assert x * s * (s - b) + Q(s) == s * (s - b) * (X - m(s) * P(s))
    assert b * y0 - y * z == y0 * tau(y) * (A * b + b * x * y + ga * y) / D
    if z != b:
        q = m(z) ** 2 * (1 - b / z) * (1 - b / y) / tau(y) ** 2
        assert Fy * (m(z) * P(z) - X) == q * (X - m(y) * P(y))
    th = (1 - b / s) / tau(s)
    if th:
        assert P(s) == a / (s * s * th)
        assert b * s / a * (g / b - P(s)) == 1 - 1 / th
    assert g / b - th * (g / b - m(s) * P(s)) == g / b + (al - A * s) / s ** 2 - a * (s - b) / (b * s * (y0 - s))
    done += 1
print("Case IV: identities,", done, "points")
print("ALL IDENTITIES HOLD")

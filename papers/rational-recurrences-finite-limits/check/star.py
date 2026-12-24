"""Claim (*) of Case IV with exact fractions at random points: |f_y| |X - M(z)| < |X - M(y)| for z != y.
Also tested: x, y in J gives z in J, and X - M has opposite signs at y and z. Points close to the ends of J are included."""
import random
from collections import Counter
from fractions import Fraction as F

from recurrence import f, rand

r = random.Random(2)
parts = Counter()
closest = F(0)
for _ in range(60000):
    b, C, A = rand(r), rand(r), rand(r, 0.25)
    ga = b * C * F(r.randint(0, 20), 21)
    g = b * C - ga
    y0 = b * (1 + rand(r))
    a = g * y0
    al = a + b * A
    k = C + A / y0
    Y = min(y0, al / A) if A else y0

    def point():
        e = F(r.randint(1, 999), 1000) if r.random() < 0.7 else F(1, 2 ** r.randint(1, 40))
        return b + (Y - b) * (e if r.random() < 0.5 else 1 - e)

    x, y = point(), point()
    assert b < x < Y and b < y < Y
    X = x + k
    D = A + x * y + C * y
    z = f((al, b, ga, A, 1, C), x, y)
    assert b < z < Y and y * z < b * y0
    if z == y:
        continue
    tau = lambda s: 1 - s / y0
    pt = lambda s: (al - A * s) * tau(s) / (s * (s - b))
    theta = lambda s: (1 - b / s) / tau(s)
    M = lambda s: pt(s) - max(theta(s) - 1, F(0)) * (g / b - pt(s))
    left, right = a * X / D ** 2 * abs(X - M(z)), abs(X - M(y))
    assert left < right, (al, b, ga, A, C, x, y)
    assert (X - M(y)) * (X - M(z)) < 0 and (X - M(y) > 0) == (y > z)
    closest = max(closest, left / right)
    parts["y < phi, theta(z) <= 1" if y < z and theta(z) <= 1 else "y < phi, theta(z) > 1" if y < z else "y > phi, theta(y) <= 1" if theta(y) <= 1 else "y > phi, theta(y) > 1"] += 1
print("claim (*) holds, strictly, at", sum(parts.values()), "random points")
for name in sorted(parts):
    print("  part", name + ":", parts[name])
print("largest ratio of the two sides, rounded down: %d.%06d" % divmod(int(closest * 10 ** 6), 10 ** 6))

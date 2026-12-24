"""Checks for PROOF.md: times of slides without friction from (0, 1) to (b, 0). Standard Python only.
Units: height 1, 2g = 1, so the speed at depth h is sqrt(h). The checks 1 and 2 are exact, the others use
floating-point numbers and are tests, not proofs. Run: python3 check.py"""
from fractions import Fraction as F
from math import sqrt, sin, cos, pi, hypot, isqrt
import random

ok = True


def report(name, good, extra=""):
    global ok
    ok = ok and good
    print(("ok    " if good else "WRONG ") + name + (": " + extra if extra else ""))


def root(q):
    """exact square root of a rational number that is a square"""
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    assert n * n == q.numerator and d * d == q.denominator
    return F(n, d)


def two_piece(b, t, sq=sqrt):
    """down to the depth t^2, then straight to (b, 0)"""
    return 2 * t + 2 * sq((1 - t)**2 + (b / (1 + t))**2)


def polygon(P):
    """time along a polygon of points (x, depth): each piece takes 2 length / (sum of the two speeds)"""
    return sum(2 * hypot(x2 - x1, h2 - h1) / (sqrt(h1) + sqrt(h2)) for (x1, h1), (x2, h2) in zip(P, P[1:]))


def angle(b):
    """the angle with (a - sin a)/(1 - cos a) = b, for 0 < b <= pi/2"""
    lo, hi = 1e-9, pi
    for _ in range(200):
        a = (lo + hi) / 2
        lo, hi = (a, hi) if (a - sin(a)) < b * (1 - cos(a)) else (lo, a)
    return lo


def fastest(b):
    return b + pi / 2 if b >= pi / 2 else angle(b) / sin(angle(b) / 2)


def chord(b):
    return 2 * sqrt(1 + b * b)


print("1. Examples by hand, exact")
report("b = 4/3: chord and corner both 10/3", 2 * root(1 + F(16, 9)) == 2 + F(4, 3) == F(10, 3))
report("b = 1, drop to depth 1/4, then straight: 8/3", two_piece(F(1), F(1, 2), root) == F(8, 3))

print("2. The inequality 1/(1 + t) <= 1 - t/2, exact for t = 0, 1/1000, ..., 1")
T = [F(i, 1000) for i in range(1001)]
report("equality only for t = 0 and t = 1", all(1 / (1 + t) <= 1 - t / 2 for t in T)
       and [t for t in T if 1 / (1 + t) == 1 - t / 2] == [0, 1])

print("3. The formula for the two-piece slides against the time of a polygon")
B = (.1, .5, 1, 4 / 3, 1.5, 2, 5)
err = max(abs(two_piece(b, i / 50) - polygon([(0, 0), (0, (i / 50)**2), (b, 1)])) for b in B for i in range(1, 50))
report("largest difference below 1e-12", err < 1e-12)

print("4. Random convex polygons, with and without a drop at the start and a level part at the end")
rng = random.Random(1)
high = low = mix = tangent = -9.
count = 20000
for _ in range(count):
    b = rng.choice(B)
    k = rng.randint(1, 5)
    s = sorted(rng.random()**rng.choice((.3, 1, 3)) for _ in range(k))     # depths of the corners
    if rng.random() < .5:
        s[0] = 0.
    w = [rng.expovariate(1)**rng.choice((1, 4)) for _ in range(k)] + [rng.choice((0, 1)) * rng.expovariate(1)]
    w = [v / sum(w) for v in w]                                             # the weights m; the last one is for s = 1
    depths = sorted(set([0.] + s + [1.]))
    P = [(b * sum(v * max(h - a, 0) / (1 - a) for v, a in zip(w, s)), h) for h in depths]
    drop_time = polygon(P + [(b, 1.)])
    average = sum(v * two_piece(b, sqrt(a)) for v, a in zip(w, s)) + w[-1] * (2 + b)
    high = max(high, drop_time - max(chord(b), 2 + b))
    mix = max(mix, drop_time - average)
    low = max(low, fastest(b) - drop_time)
    # the tangent at depth just below the corner s_i reaches the ground at b (m_1 + ... + m_i)
    i = rng.randrange(k)
    u = b * sum(v / (1 - a) for v, a in zip(w[:i + 1], s))
    x = b * sum(v * (s[i] - a) / (1 - a) for v, a in zip(w[:i + 1], s))
    tangent = max(tangent, abs(x + (1 - s[i]) * u - b * sum(w[:i + 1])))
report(f"{count} polygons: none above max(chord, corner)", high < 1e-12)
report("none above the average of its two-piece slides", mix < 1e-12)
report("none below the fastest slide", low < 1e-12)
report("the ground points of the tangents have the weights m", tangent < 1e-9)

print("5. The cycloid: time angle / sin(angle/2) against a polygon with 4000 points on the curve")


def on_cycloid(b, n=4000):
    a = angle(b) if b < pi / 2 else pi
    P = [((v - sin(v)) / (1 - cos(a)), (1 - cos(v)) / (1 - cos(a))) for v in (a * i / n for i in range(n + 1))]
    return polygon(P + [(b, 1.)])


report("largest difference below 1e-5", max(abs(on_cycloid(b) - fastest(b)) for b in B) < 1e-5)

print("6. Table: times without units, and in seconds for the height 2 m and g = 9.81 m/s^2")
unit = sqrt(2 / (2 * 9.81))
print("   base/height  fastest   chord  corner | base    fastest   chord  corner")
for b in (.5, 1, 4 / 3, pi / 2, 2, 3):
    v = (fastest(b), chord(b), 2 + b)
    print(f"   {b:11.4f} " + "".join(f"{q:8.4f}" for q in v) + f" | {2 * b:4.2f} m " + "".join(f"{q * unit:8.3f}" for q in v))

print("7. Planted errors: these false statements must be recognised as false")
report("'the chord is always the slowest'", not chord(1) >= 2 + 1)
report("'the corner is always the slowest'", not 2 + 2 >= chord(2))
report("'the switch is at b = 1.3'", not 2 + 1.32 <= chord(1.32))
report("'some two-piece slide is slower than both ends'",
       not any(two_piece(b, i / 100) > max(chord(b), 2 + b) + 1e-12 for b in B for i in range(101)))
report("'b + pi/2 is reached for b = 1'", not abs(fastest(1) - (1 + pi / 2)) < 1e-3)

print("ALL CHECKS PASS" if ok else "SOME CHECK FAILED")
raise SystemExit(not ok)

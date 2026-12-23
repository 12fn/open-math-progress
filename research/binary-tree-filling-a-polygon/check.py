"""Tests for the page on binary trees that fill a polygon. Standard library only.

An end point is 1 + sum of exp(i theta s_k), k = 1..n, for a walk s_0 = 0, s_k = s_(k-1) +- 1.
Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import cmath
import math
import random
import sys


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def endpoints(theta, n, q=None):
    """All different end points after n branchings (rounded to 7 digits). For theta = 360 p/q use s mod q."""
    level = {0: {(1.0, 0.0)}}
    for _ in range(n):
        new = {}
        for s, pts in level.items():
            for r in (s + 1, s - 1):
                r = r % q if q else r
                w = cmath.exp(1j * theta * r)
                new.setdefault(r, set()).update((round(x + w.real, 7) + 0.0, round(y + w.imag, 7) + 0.0) for x, y in pts)
        level = new
    return {complex(*z) for pts in level.values() for z in pts}


def corners(theta, q):
    return [math.cos(theta / 2) * cmath.exp(1j * theta * (j + 0.5)) for j in range(q)]


def outside(z, poly):
    """Distance of z from the convex polygon with the given corners (0 inside)."""
    c = sorted(poly, key=cmath.phase)
    best, inside = math.inf, True
    for a, b in zip(c, c[1:] + c[:1]):
        side = b - a
        inside = inside and (side.conjugate() * (z - a)).imag >= -1e-9
        t = max(0.0, min(1.0, (side.conjugate() * (z - a)).real / abs(side) ** 2))
        best = min(best, abs(z - a - t * side))
    return 0.0 if inside else best


def weights(z, poly):
    """z = w0 a + w1 b + w2 c with corners a, b, c of the polygon and weights >= 0: list of (index, weight)."""
    order = sorted(range(len(poly)), key=lambda j: cmath.phase(poly[j]))
    for x, y in zip(order[1:], order[2:]):
        a, b, c = poly[order[0]], poly[x], poly[y]
        d = ((b - a).conjugate() * (c - a)).imag
        u = ((z - a).conjugate() * (c - a)).imag / d
        v = ((b - a).conjugate() * (z - a)).imag / d
        if min(u, v, 1 - u - v) > -1e-9:
            return [(order[0], max(1 - u - v, 0.0)), (x, max(u, 0.0)), (y, max(v, 0.0))]
    need(False, "point not in the polygon")


def walk(z, theta, q, n):
    """The end point of the walk that the proof builds for the point n z of the polygon n P (n >= q)."""
    extra = {j: 2 * math.floor((n - q) * w / 2) for j, w in weights(z, corners(theta, q))}
    s = []
    for j in range(q):
        if j:
            s.append(j)
        s += [j + 1, j] * (extra.get(j, 0) // 2)
    need(len(s) <= n and n - len(s) <= 6, "number of free steps")
    while len(s) < n:
        s.append((s[-1] if s else 0) + 1)
    need(all(abs(a - b) == 1 for a, b in zip([0] + s, s)), "a walk with steps +-1")
    return 1 + sum(cmath.exp(1j * theta * k) for k in s)


rng = random.Random(6)
FRACTIONS = ((1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 7), (2, 7), (3, 7), (3, 8), (4, 9), (5, 12), (9, 20))

# ---------- Part 1: every end point is within q of n P ----------
for p, q, n in ((1, 3, 30), (1, 4, 30), (1, 5, 14), (2, 5, 14), (1, 6, 24), (1, 7, 11), (2, 7, 11), (3, 7, 11), (1, 8, 12), (3, 8, 12)):
    theta = 2 * math.pi * p / q
    pts = endpoints(theta, n, q)
    big = [n * m for m in corners(theta, q)]
    far = max(outside(z, big) for z in pts)
    need(far <= q, "distance from n P")
    print("%d/%d of a full turn, n = %d: %d different end points, distance from nP at most %.3f" % (p, q, n, len(pts), far))

# ---------- Part 2: every point of n P is within 2q + 11 of an end point: the walk of the proof ----------
worst = 0.0
for p, q in FRACTIONS:
    theta = 2 * math.pi * p / q
    poly = corners(theta, q)
    for n in (q, q + 1, 3 * q + 2, 200, 1001):
        for _ in range(25):
            x = [rng.expovariate(1) ** 2 for _ in poly]
            z = rng.choice((1, sum(x) / max(x))) * sum(a * m for a, m in zip(x, poly)) / sum(x)
            if outside(z, poly) > 0:
                z = rng.choice(poly)
            gap = abs(walk(z, theta, q, n) - n * z)
            need(gap <= 2 * q + 11 + 1e-9, "distance of the walk from n z")
            worst = max(worst, gap / (2 * q + 11))
print("walks of the proof:", len(FRACTIONS) * 125, "- all end within 2q + 11 of the goal (at most %.2f times this bound)" % worst)

# ---------- Part 3: the position of the polygon ----------
for q in range(3, 40):
    for p in range(1, (q + 1) // 2):
        if math.gcd(p, q) == 1:
            far = max(m.real for m in corners(2 * math.pi * p / q, q)) / math.cos(math.pi * p / q)
            low = -min(m.real for m in corners(2 * math.pi * p / q, q)) / math.cos(math.pi * p / q)
            need(abs(far - (1 if p % 2 == 0 else math.cos(math.pi / q))) < 1e-9, "corner or side in the direction of the trunk")
            need(p % 2 == 0 or q % 2 == 0 or abs(low - 1) < 1e-9, "corner in the opposite direction")
print("position: a corner points in the direction of the trunk for even p, a side faces it for odd p (0 < p < q/2, q < 40)")

# ---------- Part 4: q = 1 and q = 2 ----------
need(all(endpoints(0.0, n, 1) == {n + 1} for n in range(1, 8)), "q = 1")
need(all(endpoints(math.pi, n, 2) == {1 if n % 2 == 0 else 0} for n in range(1, 8)), "q = 2")
print("q = 1: the only end point is n + 1; q = 2: it is 1 or 0")
need(endpoints(math.pi / 2, 20, 4) == {complex(1 + a, b) for a in range(-10, 11, 2) for b in range(-10, 11, 2)}, "square grid")
print("right angles, n = 20: the end points are the 121 points of a square grid; the middle one is reached by",
      math.comb(10, 5) ** 2, "of the", 2 ** 20, "branches")

# ---------- Part 5: the mean square distance over all 2^n branches ----------
for theta in (2 * math.pi / 5, 2 * math.pi / 7, 1.0, 2.5):
    n, c = 12, math.cos(theta)
    total = 0.0
    for bits in range(2 ** n):
        s, z = 0, 0j
        for k in range(n):
            s += 1 if bits >> k & 1 else -1
            z += cmath.exp(1j * theta * s)
        total += abs(z) ** 2
    exact = sum(c ** abs(k - l) for k in range(n) for l in range(n))
    need(abs(total / 2 ** n - exact) < 1e-7 and exact <= n * (1 + abs(c)) / (1 - abs(c)), "mean square")
print("mean square distance from the point 1: formula and bound agree for n = 12 and four angles")

# ---------- Part 6: an irrational angle ----------
theta, n = 1.0, 15
pts = endpoints(theta, n)
far = max(abs(z) for z in pts)
need(far <= n * math.cos(0.5) + 2, "bound for the disc")
print("angle of 1 radian, n = 15: %d different end points, largest distance %.3f, bound n cos(1/2) + 2 = %.3f" % (len(pts), far, n * math.cos(0.5) + 2))
print("ALL TESTS PASSED")

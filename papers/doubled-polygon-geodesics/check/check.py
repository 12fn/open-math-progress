"""Tests for the paper "The minimizing index of doubled regular polygons with an odd number of sides". Tests, not proofs.
Every test is repeated with a planted error, which it has to notice. Standard library only, one process."""
import os
import random
import sys
from fractions import Fraction
from math import atan2, ceil, cos, gcd, hypot, pi, sin, tan

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from geo import Doubled  # noqa: E402

random.seed(20261224)


def fail(text):
    print("TEST FAILS:", text)
    sys.exit(1)


def need(ok, text):
    if not ok:
        fail(text)


def caught(ok, text):
    """ok is the result of a test with a planted error"""
    if ok:
        fail("planted error not noticed: " + text)


def least_prime(n):
    return next(q for q in range(2, n + 1) if n % q == 0)


def start(X):
    while True:
        p = (random.uniform(-1, 1), random.uniform(-1, 1))
        if X.inside(p):
            return p


def middle_line(X, p, u):
    """The closed geodesic in the middle of the strip of the geodesic from p in the direction u, or None."""
    g = X.trace(p, u)
    s = (g.left[0] - g.right[0]) / 2
    p = (p[0] - s * u[1], p[1] + s * u[0])
    return X.trace(p, u) if X.inside(p) else None


# ---- 1. closed geodesics found by unfolding, without any theory: index and Lemma 1
def lemma_1(g, factor=1.0):
    """The arc with ends A, B at the distance m = gap * cot(theta) on both sides of the foot of the vertex: there is a second path of
    the same length (the arc turned about the vertex: exchange the faces and reflect), and longer arcs do not minimize."""
    X, m = g.X, factor * g.gap / tan(g.X.theta)
    a, b = g.at(g.foot - m), g.at(g.foot + m)
    axes = [(cos(t), sin(t)) for t in (atan2(y, x) for x, y in X.vertex)]

    def turned(q, axis):
        c = 2 * (q[1][0] * axis[0] + q[1][1] * axis[1])
        return 1 - q[0], (c * axis[0] - q[1][0], c * axis[1] - q[1][1])

    def same(p, q):
        return X.distance(*p, *q) < 1e-7
    turn = any(same(turned(a, x), b) and same(turned(b, x), a) and not same(turned(g.at(g.foot), x), g.at(g.foot)) for x in axes)
    return turn and g.excess(g.foot - 1.02 * m, 2.04 * m) > 1e-9


def geodesics(n, radius):
    X, out = Doubled(n), {}
    for angle in X.directions(radius):
        u = (cos(angle), sin(angle))
        for _ in range(3 * n if n < 9 else 24):
            g = middle_line(X, start(X), u)
            if g:
                out.setdefault((round(g.length, 5), round(g.height, 5)), g)
    return list(out.values())


print("1. Closed geodesics on the doubled n-gon, traced without theory (middle lines of the strips)")
found = {}
for n, radius in ((3, 14), (5, 11), (7, 9), (9, 7), (15, 4.2), (21, 3)):
    q, found[n] = least_prime(n), geodesics(n, radius)
    table = []
    for g in found[n]:
        need(g.height <= 2, "height of a strip")
        need(lemma_1(g), f"Lemma 1, n = {n}")
        caught(lemma_1(g, 0.9), "wrong size of the triangle in Lemma 1")
        bound = g.length / (2 * g.gap / tan(pi / n))
        need(bound > 2 * q - 1e-7, f"lower bound, n = {n}")
        need(not g.minimizes(2 * q - 1), f"a geodesic with index below 2q, n = {n}")
        if bound < 6 * q + 8:
            k = g.index()
            need(k == ceil(bound - 1e-7), "index and bound")
            table.append((k, g.period))
    table.sort()
    need(table[0][0] == 2 * q, f"least index, n = {n}")
    need(n == 3 or all(p == 2 * q for k, p in table if k == 2 * q), "Theorem 2: least index only for curves with 2q segments")
    caught(any(k == 2 * q for k, _ in table) and all(g.minimizes(2 * q - 1) for g in found[n]), "index 2q - 1")
    print(f"   n = {n:2}: {len(found[n]):3} geodesics, least index {table[0][0]:2} = 2*{q}; smallest (index, segments): {table[:4]}")
caught(min(g.index() for g in found[9] if g.period == 6) == 18, "index 2n in place of 2q for n = 9")

# ---- 2. the curves through midpoints
print("2. Curves through midpoints of edges (Lemma 7)")


def two_paths(n, step, shift=0.0):
    """least value of distance minus length over the arcs with the length of one segment"""
    X = Doubled(n)
    ends = []
    for e in (-step, 0, step):
        (x, y), (dx, dy) = X.middle[e % n], X.along[e % n]
        s = shift if e == 0 else -shift
        ends.append((x + s * dx, y + s * dy))
    a, m, b = ends
    worst = 9.0
    long1, long2 = hypot(m[0] - a[0], m[1] - a[1]), hypot(b[0] - m[0], b[1] - m[1])
    for i in range(401):
        t = i / 400
        p = (m[0] + t * (a[0] - m[0]), m[1] + t * (a[1] - m[1]))
        r = (long1 - t * long1) / long2                                   # the same total length as one segment
        q = (m[0] + r * (b[0] - m[0]), m[1] + r * (b[1] - m[1]))
        worst = min(worst, X.distance(0, p, 1, q) - long1)
    return worst


cases = [(n, s) for n in range(3, 46, 2) for s in range(1, n // 2 + 1)]
need(all(two_paths(n, s) > -1e-12 for n, s in cases), "a curve through midpoints")
caught(two_paths(9, 3, 0.02) > -1e-12, "curve moved off the midpoints")
for _ in range(500):
    a, b, r, w = (Fraction(random.randint(-30, 30), random.randint(1, 30)) for _ in range(4))
    if a == b == 0:
        continue
    S, C = 2 * a * b / (a * a + b * b), (a * a - b * b) / (a * a + b * b)
    T = 1 + r * r - 2 * r * C * w
    product = T * T - 4 * r * r * S * S * (1 - w * w)
    need(product - (2 * S * S - T) ** 2 == 4 * S * S * (C - r * w) ** 2, "identity of Lemma 7")
    if r * S * C * w != 0:
        caught(product - (2 * S * S - T) ** 2 == 4 * S * S * (C + r * w) ** 2, "sign in the identity")
print(f"   {len(cases)} pairs (n, step), n <= 45: each arc as long as one segment is a shortest path; identity exact at 500 rational points")

# ---- 3. the numbers Phi and E (Lemma 4): crossings of the cylinders, counted
print("3. The invariants Phi and E on the double n-gon (Lemma 4)")


def crossings(n, labels, power=2):
    """A closed path crosses the edges labels[0], labels[1], ... at their midpoints, from P to -P and back. Counts how often it crosses
    the core of C_j upwards, weighted with j, and compares with -E."""
    X, m, total = Doubled(n), n // 2, 0
    level = [-cos((2 * j + 1) * pi / n) for j in range(m + 1)]
    cores = [level[j - 1] + 0.49 * (level[j] - level[j - 1]) for j in range(1, m + 1)]
    lower = [-level[j] + 0.49 * (level[j] - level[j - 1]) for j in range(1, m + 1)]          # the same cores in -P
    for i, e in enumerate(labels):
        up0, up1 = X.middle[labels[i - 1]][1], X.middle[e][1]             # a segment in P if i is even, else in -P
        heights = cores
        if i % 2:
            up0, up1, heights = -up0, -up1, lower
        for j, h in enumerate(heights, 1):
            total += j * ((up0 < h < up1) - (up1 < h < up0))
    rep = [(e + m) % n - m for e in labels]
    return total == -sum((-1) ** (i + 1) * abs(e) ** power for i, e in enumerate(rep))


paths = [(n, [random.randrange(n) for _ in range(2 * random.randint(1, 9))]) for n in range(3, 40, 2) for _ in range(40)]
need(all(crossings(n, p) for n, p in paths), "sum of j (g.C_j) = -E(g)")
caught(all(crossings(n, p, 1) for n, p in paths), "E with first powers")
for n in range(3, 200, 2):
    A = ((1, -2), (1, -1))                                                # T R^-1 on (Phi, E); its square is the rotation by pi
    square = [[sum(A[i][k] * A[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]
    need(square == [[-1, 0], [0, -1]], "relation of T and R")
print(f"   weighted crossings of the cylinders equal -E on {len(paths)} random closed paths, n <= 39 (E taken with the labels -m..m)")


# ---- 4. orbit vectors
def orbit(n, bound, sign=1):
    """Vectors v with |v|^2 <= bound from e_1 by the steps of Lemma 5, with F, D. sign = -1: planted error."""
    th, out, todo = pi / n, [(1.0, 0.0, 1, 0, 0.0)], [(1.0, 0.0, 1, 0)]
    cot = 1 / tan(th)
    while todo:
        x1, y1, F1, D1 = todo.pop()
        for mirror in ((1, -1) if y1 > 0 else (1,)):
            for k in range(1, n // 2 + 1):
                c, s = cos(k * th), sin(k * th)
                x, y, D = c * x1 - s * mirror * y1, s * x1 + c * mirror * y1, mirror * D1 + k * F1
                if x < -1e-12 or y < x * tan(th) - 1e-12:
                    continue
                for eps, t in ((1, 1), (-1, 2)):
                    while True:
                        X = 2 * t * y * cot + eps * x
                        size = X * X + y * y
                        if size > bound:
                            break
                        t += 1
                        if y > X * tan(th / 2) + 1e-12:                   # not in the sector: reached by other steps
                            continue
                        F = 2 * sign * (t - 1) * D + eps * F1
                        growth = size / (x1 * x1 + y1 * y1) - abs(F / F1)
                        out.append((X, y, F, D, growth))
                        todo.append((X, y, F, D))
    return out


print("4. Orbit vectors (Lemmas 5 and 6)")
for n, bound in ((3, 900), (5, 900), (7, 900), (9, 500), (15, 300), (21, 200), (35, 150)):
    vectors = orbit(n, bound)
    q = least_prime(n)
    for x, y, F, D, growth in vectors:
        need(F > 0 and F % 2 == 1 and 0 <= 2 * D <= F, "F odd and positive, D between 0 and F/2")
        if y > 0:
            need(x * x + y * y > 1 + 8 * cos(pi / n) ** 2 - 1e-9, "smallest vectors")
            if n >= 7:
                need(growth > 0, "growth of F")
    ratio = min((x * x + y * y) / F for x, y, F, _, _ in vectors if y > 0)
    if n >= 7:
        need(ratio > 1, "|v|^2 >= F")
    else:
        need(min(x * x + y * y for x, y, F, _, _ in vectors if F % q == 0) > q - 1e-9, "n = 3, 5")
    print(f"   n = {n:2}: {len(vectors):5} vectors with |v|^2 <= {bound}, least |v|^2/F for v not horizontal {ratio:.4f}")
    if n == 7:
        caught(ratio >= 3, "|v|^2 >= 3F for n = 7, where it is false")


def estimate(n, steps=2000):
    """2 cot^2(theta) sin^2(psi) >= psi/theta + 1/2 for theta <= psi <= pi/2"""
    th = pi / n
    grid = (th + (pi / 2 - th) * i / steps for i in range(steps + 1))
    return all(2 * (sin(x) / tan(th)) ** 2 >= x / th + 0.5 for x in grid)


need(all(estimate(n) for n in range(7, 402, 2)), "estimate in Lemma 6")
caught(estimate(5), "estimate for n = 5, where it is false")
print("   the estimate of Lemma 6 holds on a grid for odd n from 7 to 401, and fails for n = 5")


# ---- 5. the number F by exact arithmetic in Z[zeta], n = p prime
def exact(p, words, wrong=0):
    """v = g e_1 as an element of Z[zeta], zeta = exp(2 pi i/p), for random words g in R and T. R is multiplication by -zeta^((p+1)/2), T adds
    (zeta+1)/(zeta-1) (v - conj v). Modulo the prime 1 - zeta the class of v is the sum of the coefficients. It has to be +-F mod p."""
    good, half = True, (p + 1) // 2
    for word in words:
        v, F, D = [1] + [0] * (p - 1), 1, 0
        for letter in word:
            if letter == "R":
                v = [-v[(i - half) % p] for i in range(p)]
                F, D = -F, -(D + F)
            else:
                d = [v[i] - v[-i % p] for i in range(p)]                  # v - conj v, sum of coefficients 0
                w = [0] * p                                               # w (zeta - 1) = d
                for i in range(1, p):
                    w[i] = w[i - 1] - d[i]
                v = [v[i] + w[i] + w[i - 1] for i in range(p)]
                F = F + (2 + wrong) * D
        # a sum over all powers of zeta is 0 and has p equal coefficients, so the class mod p is well defined
        good = good and (sum(v) - F) % p == 0
    return good


for p in (3, 5, 7, 11, 13, 17):
    words = ["".join(random.choice("RT") for _ in range(random.randint(1, 60))) for _ in range(300)]
    need(exact(p, words), "class of v modulo 1 - zeta")
    caught(exact(p, words, -4), "wrong sign of the twist")
print("5. F mod p equals the class of v modulo 1 - zeta in Z[zeta], exact, 300 words for each p = 3, 5, 7, 11, 13, 17")


# ---- 6. lengths and heights of the strips against traced geodesics
def predicted(n, v, F):
    th, out = pi / n, []
    for j in range(1, n // 2 + 1):
        around = 4 * sin(2 * j * th) * cos(th)
        out.append((n // gcd(n, j * F) * v * around, around * tan(th) / (2 * v)))
    return out


def compare(n, vectors, sign=1):
    X, traced, wrong = Doubled(n), 0, 0
    for x, y, F, D, _ in vectors:
        v = hypot(x, y)
        strips = predicted(n, v, F)
        for _ in range(12):
            g = X.trace(start(X), (x / v, y / v))
            traced += 1
            wrong += not any(abs(g.length - a) < 1e-5 and abs(g.height - b) < 1e-5 for a, b in strips)
    return traced, wrong


print("6. Lengths and heights of the strips (Lemmas 2 to 4) against traced geodesics")
for n, bound in ((3, 200), (5, 120), (7, 90), (9, 90), (15, 70), (21, 60)):
    for sign in (1, -1):
        vectors = [w for w in orbit(n, bound, sign) if w[2]]
        some = []                                                         # at most 6 vectors for each value of gcd(F, n)
        for g in range(1, n + 1):
            some += [w for w in vectors if gcd(w[2], n) == g][:6]
        traced, wrong = compare(n, some)
        if sign == 1:
            need(wrong == 0, f"length or height, n = {n}")
            print(f"   n = {n:2}: {len(some):2} directions, gcd(F, n) in {sorted({gcd(w[2], n) for w in some})}, {traced} geodesics, all as predicted")
        elif n in (9, 15, 21):
            caught(wrong == 0, "wrong sign of the twist")
print("ALL TESTS PASS")

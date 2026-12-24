"""Checks for README.md and PROOF.md with exact fractions. Standard Python only.
usage: python3 check.py"""
from fractions import Fraction as F
from itertools import combinations, product
import random

rng = random.Random(1)


def d2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def sums(P):
    """(sum of squared sides, sum of squared diagonals, number of diagonals)"""
    n = len(P)
    side = sum(d2(P[i], P[(i + 1) % n]) for i in range(n))
    diag = [d2(P[i], P[j]) for i, j in combinations(range(n), 2) if j - i not in (1, n - 1)]
    return side, sum(diag), len(diag)


def ratio(P):
    s, d, k = sums(P)
    return F(d, k) / F(s, len(P))


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def strict(P):
    return all(orient(*t) > 0 for t in combinations(P, 3))


def up_down(x):
    """Goes once up and once down, read cyclically from a smallest number on."""
    k = x.index(min(x))
    y = x[k:] + x[:k + 1]
    # a smallest number may be repeated: begin at the first one of a block
    down = False
    for u, v in zip(y, y[1:]):
        if v < u:
            down = True
        elif v > u and down:
            return False
    return True


def four_points(x):
    return all(min(a, c) <= max(b, d) and min(b, d) <= max(a, c) for a, b, c, d in combinations(x, 4))


def gap(x):
    """3 * sum of squared deviations from the mean, minus the sum of squared steps"""
    n, m = len(x), F(sum(x), len(x))
    return 3 * sum((t - m) ** 2 for t in x) - sum((x[i] - x[(i + 1) % n]) ** 2 for i in range(n))


def is_flat(x):
    """two neighbours, all others in the middle between them"""
    n = len(x)
    return any(all(2 * x[j] == x[i] + x[(i + 1) % n] for j in range(n) if j not in (i, (i + 1) % n)) for i in range(n))


def random_polygon(n):
    """strictly convex, integer vertices: sorted edge vectors with sum 0"""
    while True:
        E = [(rng.randint(-30, 30), rng.randint(-9, 9)) for _ in range(n - 1)]
        E.append((-sum(e[0] for e in E), -sum(e[1] for e in E)))
        if (0, 0) in E:
            continue
        half = lambda e: 0 if e[1] > 0 or (e[1] == 0 and e[0] > 0) else 1
        up = sorted((e for e in E if half(e) == 0), key=lambda e: F(-e[0], e[1]) if e[1] else F(-10**9))
        lo = sorted((e for e in E if half(e) == 1), key=lambda e: F(-e[0], e[1]) if e[1] else F(-10**9))
        P, x, y = [], 0, 0
        for e in up + lo:
            x, y = x + e[0], y + e[1]
            P.append((x, y))
        if strict(P):
            return P


def bent(n, e):
    xs = [F(-1)] + [e * i for i in range(1, n - 1)] + [F(1)]
    return [(x, e * (x * x - 1)) for x in xs]


def flat(n):
    return [(-1, 0)] + [(0, 0)] * (n - 2) + [(1, 0)]


bad = 0


def report(name, ok):
    global bad
    bad += not ok
    print(("ok      " if ok else "WRONG   ") + name)


print("1. The examples of the page: (mean squared diagonal) / (mean squared side)")
H = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]  # affine image of the regular hexagon
for name, P, want in [("flat pentagon A, M, M, M, B", flat(5), F(2, 3)),
                      ("square", [(0, 0), (1, 0), (1, 1), (0, 1)], F(2)),
                      ("trapezoid with a = 2", [(-2, 0), (-1, -1), (1, -1), (2, 0)], F(5, 3)),
                      ("trapezoid with a = 10", [(-10, 0), (-1, -1), (1, -1), (10, 0)], F(61, 71)),
                      ("trapezoid with a = 100", [(-100, 0), (-1, -1), (1, -1), (100, 0)], F(5101, 7451)),
                      ("affine regular hexagon", H, F(10, 3))]:
    s, d, k = sums(P)
    report(f"{name}: sides {s}/{len(P)}, diagonals {d}/{k}, quotient {ratio(P)} = {float(ratio(P)):.4f}", ratio(P) == want)

print("2. Numbers on a line: all cyclic sequences of n numbers from 0, 1, ..., k")
for n, k in [(3, 6), (4, 6), (5, 4), (6, 4), (7, 3), (8, 2)]:
    total = eq = 0
    ok = True
    for x in product(range(k + 1), repeat=n):
        u = up_down(x)
        ok &= u == four_points(x)
        if u:
            total += 1
            g = gap(x)
            ok &= g >= 0
            if len(set(x)) > 1:
                eq += g == 0
                ok &= (g == 0) == (n == 3 or is_flat(x))
    report(f"n = {n}, k = {k}: {total} sequences go up once and down once, {eq} not constant ones have equality", ok)

print("3. Random strictly convex polygons with integer vertices")
for n in range(4, 11):
    ok, low = True, F(100)
    for _ in range(200):
        P = random_polygon(n)
        s, d, k = sums(P)
        r = ratio(P)
        low = min(low, r)
        ok &= r > F(2, 3) and k == n * (n - 3) // 2 and 3 * (s + d) > n * s
        for u, v in [(1, 0), (0, 1), (2, 3), (-5, 1)]:
            x = [u * p[0] + v * p[1] for p in P]
            ok &= up_down(x) and gap(x) >= 0
        ok &= F(3, n) * (s + d) - s == gap([p[0] for p in P]) + gap([p[1] for p in P])
    report(f"n = {n}: 200 polygons, smallest quotient {float(low):.4f}", ok)

print("4. The flat polygon, and strictly convex polygons near it")
report("the flat polygon has the quotient 2/3 for n = 4, ..., 40", all(ratio(flat(n)) == F(2, 3) for n in range(4, 41)))
for n in (4, 5, 8, 12):
    R = []
    for q in (100, 1000, 10000):
        P = bent(n, F(1, q))
        assert strict(P)
        R.append(ratio(P))
    report(f"n = {n}: bent by 1/100, 1/1000, 1/10000: " + ", ".join(f"{float(r):.6f}" for r in R), F(2, 3) < R[2] < R[1] < R[0] and R[2] < F(2, 3) + F(1, 400))

print("5. Four vertices: sides = diagonals + 4 (distance of the midpoints of the diagonals) squared")
ok = True
for _ in range(500):
    A, B, C, D = [(rng.randint(-20, 20), rng.randint(-20, 20)) for _ in range(4)]
    s, d, _k = sums([A, B, C, D])
    ok &= s == d + (A[0] + C[0] - B[0] - D[0]) ** 2 + (A[1] + C[1] - B[1] - D[1]) ** 2
report("500 quadruples of points", ok)

print("6. False statements must be recognised as false")
Z = [(0, 0), (1, 0)]
report("planted error: not convex, A, B, A, B: quotient 0", ratio(Z * 2) == 0 and not strict(Z * 2))
report("... and A, B, A, B, A, B: quotient 1/3", ratio(Z * 3) == F(1, 3))
report("... though no three of these vertices make a right turn", all(orient(*t) >= 0 for t in combinations(Z * 3, 3)))
report("planted error: a constant larger by 1/1000 fails for a strictly convex octagon", ratio(bent(8, F(1, 10000))) < F(2, 3) + F(1, 1000))
report("planted error: the middle vertices at one third do not have equality", ratio([(0, 0), (1, 0), (1, 0), (3, 0)]) > F(2, 3))
X = [(0, 0), (2, 0), (1, -3), (1, 3)]
report("a crossing quadrilateral with quotient 2/3 that is not flat: two directions are not enough for equality", ratio(X) == F(2, 3) and not strict(X))
print("ALL CHECKS PASS" if not bad else f"{bad} CHECKS WRONG")
raise SystemExit(bad > 0)

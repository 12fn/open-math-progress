"""Checks for README.md: the lemma and Theorems 1 to 4. Standard library only. Parts 1 and 2 use fractions,
parts 3 to 5 use 50 digits. Stops with a message at the first failure. Tests, not a proof."""
import math
import random
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50
EPS = D(10) ** -30
rnd = random.Random(2026)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- Parts 1 and 2: exact. A pair (x, y) stands for the point (x, y * sqrt(3) * n), so scalar products are rational ----------
def exact(m, c, t):
    """Triangle in the ellipse with half axes m, n = sqrt(m^2 - c^2), centre 0, one corner at an angle given by t."""
    w = 3 * (m * m - c * c)                                          # 3 n^2
    dot = lambda v, z: v[0] * z[0] + w * v[1] * z[1]
    p, q = (1 - 3 * t * t) / (1 + 3 * t * t), 2 * t / (1 + 3 * t * t)  # cos = p, sin = sqrt(3) q
    cs = [(p, q), (-p / 2 - 3 * q / 2, p / 2 - q / 2), (-p / 2 + 3 * q / 2, -p / 2 - q / 2)]
    return [(m * x, y) for x, y in cs], dot


def sub(v, z):
    return (v[0] - z[0], v[1] - z[1])


def add(v, z, t=1):
    return (v[0] + t * z[0], v[1] + t * z[1])


def kappas(T, d, dot):
    out = []
    for i in range(3):
        j, k = (i + 1) % 3, (i + 2) % 3
        s = sub(T[j], T[k])
        out.append(dot(s, s) - (d[j] - d[k]) ** 2)
    return out


def test_exact(m, c, t):
    T, dot = exact(m, c, t)
    need(sum(X[0] for X in T) == 0 == sum(X[1] for X in T), "the centroid is the centre")
    for P in ((c, F(0)), (-c, F(0))):
        d = [m - P[0] * X[0] / m for X in T]
        need(all(e > 0 and dot(sub(X, P), sub(X, P)) == e * e for X, e in zip(T, d)), "distance to a focus")
        n2 = m * m - c * c
        need(kappas(T, d, dot) == [3 * n2] * 3, "lemma: the three numbers are 3 n^2")
        u = [tuple(z / e for z in sub(P, X)) for X, e in zip(T, d)]
        six = [add(T[i], u[j], d[i]) for i in range(3) for j in range(3) if j != i]
        centre, r2 = (-P[0] / 2, F(0)), 3 * n2 + 9 * c * c / 4
        need(all(dot(sub(X, centre), sub(X, centre)) == r2 for X in six), "Theorem 1: the six points are on the circle")
    return T, d


for _ in range(1000):
    m = F(rnd.randint(2, 60), rnd.randint(1, 9))
    test_exact(m, m * F(rnd.randint(0, 99), 100), F(rnd.randint(-40, 40), rnd.randint(1, 20)))
print("1. 1000 random triangles, both foci, in fractions: the three numbers are 3n^2, the six points are on the circle")
T, d = test_exact(F(5), F(4), F(0))
sides2 = [27, 63, 63]
need(sorted(d) == [3, 3, 9], "example: distances from the other focus")
need([5 - F(4) * X[0] / 5 for X in T] == [1, 7, 7], "example: distances 1, 7, 7")
need([k + (x - y) ** 2 for k, x, y in zip([27] * 3, (7, 7, 1), (7, 1, 7))] == sides2, "example: sides")
dot = exact(F(5), F(4), F(0))[1]
need([dot(sub(T[(i + 1) % 3], T[(i + 2) % 3]), sub(T[(i + 1) % 3], T[(i + 2) % 3])) for i in range(3)] == sides2, "example: squares of the sides")
print("2. The example: squares of the sides 27, 63, 63, distances 1, 7, 7 and 9, 3, 3")


# ---------- Tools with 50 digits; points are pairs ----------
def dist(v, z):
    return ((v[0] - z[0]) ** 2 + (v[1] - z[1]) ** 2).sqrt()


def det(v, z):
    return v[0] * z[1] - v[1] * z[0]


def area2(A, B, C):
    return det(sub(B, A), sub(C, A))


def meet(A, v, B, w):
    return add(A, v, det(sub(B, A), w) / det(v, w))


def rand_triangle():
    while True:
        T = [(D(rnd.randint(-10**6, 10**6)) / 10**5, D(rnd.randint(-10**6, 10**6)) / 10**5) for _ in range(3)]
        if abs(area2(*T)) > 5:
            return T


def bary(T, w):
    s = sum(w)
    return tuple(sum(x * X[i] for x, X in zip(w, T)) / s for i in (0, 1))


def lengths(T):
    return [dist(T[1], T[2]), dist(T[2], T[0]), dist(T[0], T[1])]


def circumcentre(T):
    (A, B, C), mid = T, lambda X, Y: ((X[0] + Y[0]) / 2, (X[1] + Y[1]) / 2)
    turn = lambda v: (-v[1], v[0])
    return meet(mid(A, B), turn(sub(B, A)), mid(A, C), turn(sub(C, A)))


def x55(T):
    """Internal centre of similitude of the incircle and the circumcircle, from the definition."""
    s, I, O = sum(lengths(T)), bary(T, lengths(T)), circumcentre(T)
    r, R = abs(area2(*T)) / s, dist(O, T[0])
    return tuple((R * i + r * o) / (R + r) for i, o in zip(I, O))


def x7(T):
    """Gergonne point: the lines from the corners to the touching points of the incircle."""
    a, b, c = lengths(T)
    s = (a + b + c) / 2
    on_bc = add(T[1], sub(T[2], T[1]), (s - b) / a)
    on_ca = add(T[2], sub(T[0], T[2]), (s - c) / b)
    return meet(T[0], sub(on_bc, T[0]), T[1], sub(on_ca, T[1]))


def reflect(P, U, V):
    v = sub(V, U)
    t = ((P[0] - U[0]) * v[0] + (P[1] - U[1]) * v[1]) / (v[0] ** 2 + v[1] ** 2)
    foot = add(U, v, t)
    return (2 * foot[0] - P[0], 2 * foot[1] - P[1])


def reflections(P, T):
    return [reflect(P, T[1], T[2]), reflect(P, T[2], T[0]), reflect(P, T[0], T[1])]


def foci(T):
    """Foci of the Steiner circumellipse, from its matrix (2/3) sum (X - G)(X - G)^T with the eigenvalues m^2, n^2."""
    G = bary(T, [D(1)] * 3)
    V = [sub(X, G) for X in T]
    re = sum(v[0] ** 2 - v[1] ** 2 for v in V) * 2 / 3
    im = sum(2 * v[0] * v[1] for v in V) * 2 / 3
    h = (re * re + im * im).sqrt()                                   # square root of re + i im
    x, y = ((h + re) / 2).sqrt(), (abs(h - re) / 2).sqrt()
    f = (x, y if im >= 0 else -y)
    return [add(G, f), add(G, f, -1)]


def inside(P, T):
    s = [area2(P, T[0], T[1]), area2(P, T[1], T[2]), area2(P, T[2], T[0])]
    return all(x > 0 for x in s) or all(x < 0 for x in s)


def vertices(T, P):
    """The six vertices of the hyperbolas with foci in two corners through P."""
    d, out = [dist(P, X) for X in T], []
    for i in range(3):
        Y, Z = T[(i + 1) % 3], T[(i + 2) % 3]
        mid, h = ((Y[0] + Z[0]) / 2, (Y[1] + Z[1]) / 2), (d[(i + 1) % 3] - d[(i + 2) % 3]) / 2 / dist(Y, Z)
        out += [add(mid, sub(Z, Y), h), add(mid, sub(Z, Y), -h)]
    return out


def spread(v):
    return max(v) - min(v)


def kap(T, P):
    d, s = [dist(P, X) for X in T], lengths(T)
    return [s[i] ** 2 - (d[(i + 1) % 3] - d[(i + 2) % 3]) ** 2 for i in range(3)]


# ---------- Part 3: only the two foci (search), and Theorem 2 ----------
def newton(T, P):
    """Plain floating point search for a point where the three numbers agree."""
    T = [(float(x), float(y)) for x, y in T]

    def f(x, y):
        d = [math.hypot(x - X[0], y - X[1]) for X in T]
        k = [(T[(i + 1) % 3][0] - T[(i + 2) % 3][0]) ** 2 + (T[(i + 1) % 3][1] - T[(i + 2) % 3][1]) ** 2
             - (d[(i + 1) % 3] - d[(i + 2) % 3]) ** 2 for i in range(3)]
        return k[0] - k[1], k[1] - k[2]
    x, y = P
    for _ in range(60):
        e = 1e-6
        a, b = f(x, y)
        ax, bx = ((s - t) / (2 * e) for s, t in zip(f(x + e, y), f(x - e, y)))
        ay, by = ((s - t) / (2 * e) for s, t in zip(f(x, y + e), f(x, y - e)))
        dd = ax * by - ay * bx
        if abs(dd) < 1e-12 or abs(x) + abs(y) > 1e3:
            return None
        dx, dy = (a * by - b * ay) / dd, (ax * b - bx * a) / dd
        z = max(1, math.hypot(dx, dy))                               # steps of length 1 at most
        x, y = x - dx / z, y - dy / z
        if abs(dx) + abs(dy) < 1e-10:
            return x, y
    return None


hits = [0, 0]
for _ in range(40):
    T = rand_triangle()
    f = [(float(x), float(y)) for x, y in foci(T)]
    for _ in range(40):
        z = newton(T, (rnd.uniform(-15, 15), rnd.uniform(-15, 15)))
        if z:
            e = [math.hypot(z[0] - q[0], z[1] - q[1]) for q in f]
            need(min(e) < 1e-5, "a point with three equal numbers that is not a focus")
            hits[e[1] < e[0]] += 1
need(min(hits) > 200, "the search finds both foci")
for _ in range(300):
    T = rand_triangle()
    O, (P, Q) = circumcentre(T), foci(T)
    r2 = dist(O, T[0]) ** 2
    X = (D(rnd.randint(-99, 99)) / 9, D(rnd.randint(-99, 99)) / 9)
    for Z in (P, Q, X):
        k, v = kap(T, Z), [dist(O, Y) ** 2 for Y in vertices(T, Z)]
        need(all(abs(v[i] - (r2 - k[i // 2] / 4)) < EPS for i in range(6)), "Theorem 2: distance R^2 - kappa/4")
        need((spread(v) < EPS) == (spread(k) < EPS) == (Z != X), "Theorem 2: a circle for the foci only")
        d = [dist(Z, Y) for Y in T]
        u = [tuple(t / e for t in sub(Z, Y)) for Y, e in zip(T, d)]
        six = [add(T[i], u[j], d[i]) for i in range(3) for j in range(3) if j != i]
        M = circumcentre([six[0], six[2], six[4]])
        need((spread([dist(M, Y) for Y in six]) < EPS) == (Z != X), "Theorem 1: a circle for the foci only")
    need(all(abs(abs(dist(P, T[i]) - dist(P, T[j])) - abs(dist(Q, T[i]) - dist(Q, T[j]))) < EPS for i, j in ((0, 1), (1, 2), (2, 0))),
         "Theorem 2: the other focus is on the three hyperbolas")
    v = vertices(T, O)                                               # the exception
    need(all(dist(v[2 * i], v[2 * i + 1]) < EPS for i in range(3)) and spread(kap(T, O)) > EPS, "the exception P = circumcentre")
print("3. Search from 1600 starting points: over 200 runs end at each focus, none elsewhere. Theorems 1 and 2: 300 random triangles")

# ---------- Part 4: Theorem 3 ----------
for _ in range(300):
    T = rand_triangle()
    P, Ge = x55(T), x7(T)
    T1 = reflections(P, T)
    need(inside(P, T) and inside(P, T1), "X55 is inside both triangles")
    need(spread([dist(Ge, X) for X in T1]) < EPS, "Theorem 3: X7 is the circumcentre of the reflection triangle")
    need(spread([dist(Ge, X) for X in vertices(T1, P)]) < EPS, "Theorem 3: the six vertices are on a circle about X7")
    need(min(dist(P, X) for X in foci(T1)) < EPS, "Theorem 3: X55 is a focus")
print("4. Theorem 3 (Conjecture 1 of 2022): 300 random triangles")

# ---------- Part 5: Theorem 4 ----------


def back(P, T1):
    """The triangle whose sides are the perpendicular bisectors of P and the corners of T1."""
    turn = lambda v: (-v[1], v[0])
    L = [(((P[0] + X[0]) / 2, (P[1] + X[1]) / 2), turn(sub(X, P))) for X in T1]
    return [meet(*L[1], *L[2]), meet(*L[2], *L[0]), meet(*L[0], *L[1])]


count = [0, 0, 0]
for _ in range(1500):
    T1, good = rand_triangle(), 0
    for P in foci(T1):
        T = back(P, T1)
        ok = dist(x55(T), P) < EPS
        need(ok == inside(P, T1), "Theorem 4: X55 exactly for a focus inside")
        need(all(dist(X, Y) < EPS for X, Y in zip(reflections(P, T), T1)), "Theorem 4: reflections")
        good += ok
    count[good] += 1
need(min(count) > 0, "all three cases occur")
print("5. Theorem 4: 1500 random triangles; number of solutions 0, 1, 2 in %d, %d, %d cases" % tuple(count))
for base, height, want in ((2, 1, 0), (5, 4, 2), (3, 4, 1)):
    T1 = [(D(0), D(height)), (-D(base) / 2, D(0)), (D(base) / 2, D(0))]
    need(sum(inside(P, T1) for P in foci(T1)) == want, "the isosceles examples")
print("   isosceles with base and height 2, 1: none; 3, 4: one; 5, 4: two")
print("ALL TESTS PASS")

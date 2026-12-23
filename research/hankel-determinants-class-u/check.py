"""Checks for README.md. Standard library only. Parts 1 to 4 use exact fractions (complex numbers with
rational real and imaginary part), parts 5 and 6 use floating point. Stops with a message at the first failure.
Lists: g[k] is the coefficient of z^k in f(z)/z, so a_n = g[n-1]."""
import cmath
import math
import random
import sys
from fractions import Fraction as F
from itertools import permutations

rnd = random.Random(5)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


class C:
    """Complex number with rational parts."""
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = F(r), F(i)

    def __add__(s, o):
        return C(s.r + o.r, s.i + o.i)

    def __sub__(s, o):
        return C(s.r - o.r, s.i - o.i)

    def __neg__(s):
        return C(-s.r, -s.i)

    def __mul__(s, o):
        return C(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

    def __eq__(s, o):
        return s.r == o.r and s.i == o.i

    def times(s, q):
        return C(s.r * q, s.i * q)

    def conjugate(s):
        return C(s.r, -s.i)

    def sq(s):
        return s.r * s.r + s.i * s.i


O, I = C(0), C(1)


def power(x, k):
    p = I
    for _ in range(k):
        p = p * x
    return p


def total(items):
    t = O
    for x in items:
        t = t + x
    return t


def mul(a, b):
    return [total(a[j] * b[k - j] for j in range(k + 1)) for k in range(len(a))]


def reciprocal(p):
    """Coefficients of 1/p, where p[0] = 1."""
    g = [I]
    for k in range(1, len(p)):
        g.append(-total(p[j] * g[k - j] for j in range(1, k + 1)))
    return g


def det(m):
    t = O
    for p in permutations(range(len(m))):
        x = I
        for i, j in enumerate(p):
            x = x * m[i][j]
        odd = sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2
        t = t - x if odd else t + x
    return t


def hankel(g, q, n):
    return det([[g[n - 1 + i + j] for j in range(q)] for i in range(q)])


def toeplitz(g, q):
    return det([[g[j - i] if j >= i else g[i - j].conjugate() for j in range(q)] for i in range(q)])


def p_of(s):
    """z/f = 1 - (z times the integral of s from 0 to z), as a list as long as s."""
    return [I, O] + [-s[k - 2].times(F(1, k - 1)) for k in range(2, len(s))]


def w_of(g):
    """Coefficients of (z/f)^2 f' - 1, from the definition."""
    p = reciprocal(g)
    w = mul(mul(p, p), [x.times(k + 1) for k, x in enumerate(g)])
    w[0] = w[0] - I
    return w


# ---------- 1. members of U with a_2 = 0 ----------
def schur_polynomial(N):
    c = [C(rnd.randint(-5, 5), rnd.randint(-5, 5)) for _ in range(rnd.randint(1, 5))]
    size = sum(abs(x.r) + abs(x.i) for x in c) or 1
    return [x.times(F(1, size)) for x in c] + [O] * (N - len(c))


def blaschke(N):
    s = [rnd.choice([C(1), C(F(3, 5), F(4, 5)), C(0, -1), C(F(-5, 13), F(12, 13))])] + [O] * (N - 1)
    for _ in range(rnd.randint(1, 2)):
        w = C(F(rnd.randint(-4, 4), 6), F(rnd.randint(-4, 4), 6))       # |w| < 1
        b = [-w] + [power(w.conjugate(), k - 1).times(1 - w.sq()) for k in range(1, N)]
        s = mul(s, b)                                                 # times (z - w)/(1 - conj(w) z)
    return s


print("1. Members of U with a_2 = 0 (exact)")
N = 14
for name, make, count in (("polynomials", schur_polynomial, 150), ("Blaschke products", blaschke, 60)):
    dets = 0
    for _ in range(count):
        s = make(N)
        g = reciprocal(p_of(s))
        need(g[1] == O and w_of(g) == [O, O] + s[:N - 2], "(z/f)^2 f' - 1 = z^2 s")
        for n in range(1, N - 1):
            h = hankel(g, 2, n)
            need(h == g[n - 1] * g[n + 1] - g[n] * g[n], "the definition of H_2(n)")
            need(h.sq() <= 1, "|H_2(n)| <= 1")
            need(s[0].sq() == 1 or h.sq() < 1, "equality only for constant s")
            dets += 1
        t = toeplitz(g, 3)
        need(t == C(1 - g[2].sq()), "T_3 = 1 - |a_3|^2")
        for n in range(1, 9):
            need(hankel(g, 3, n).sq() <= t.sq(), "|H_3(n)| <= 1 - |a_3|^2")
    print(f"   s from {name}: {count} functions, {dets} determinants, all at most 1")

# ---------- 2. the example at the top ----------
g = reciprocal(p_of([C(F(1, 2)), C(F(1, 2))] + [O] * 7))
need([x.r for x in g[:8]] == [1, 0, F(1, 2), F(1, 4), F(1, 4), F(1, 4), F(3, 16), F(3, 16)], "the example")
values = [hankel(g, 2, n).r for n in range(1, 7)]
need(values == [F(1, 2), F(-1, 4), F(1, 16), 0, F(-1, 64), F(3, 256)], "the values of the example")
print("2. The example: a_n =", ", ".join(str(x.r) for x in g[:8]))
print("   a_n a_(n+2) - a_(n+1)^2 =", ", ".join(map(str, values)))


# ---------- 3. the integral formulas, for measures with finitely many points ----------
def circle_point():
    while True:
        a, b = rnd.randint(-6, 6), rnd.randint(-6, 6)
        if a or b:
            return C(F(a * a - b * b, a * a + b * b), F(2 * a * b, a * a + b * b))


def moments(points, weights, N):
    out, pw = [], [I] * len(points)
    for _ in range(N):
        out.append(total(p.times(m) for p, m in zip(pw, weights)))
        pw = [p * x for p, x in zip(pw, points)]
    return out


def vandermonde(xs):
    v = I
    for j in range(len(xs)):
        for i in range(j):
            v = v * (xs[j] - xs[i])
    return v


def tuples(size, q):
    if q == 0:
        yield ()
        return
    for t in tuples(size, q - 1):
        for i in range(size):
            yield t + (i,)


count = 0
for _ in range(60):
    pts = [circle_point() for _ in range(rnd.randint(1, 4))]
    raw = [rnd.randint(1, 9) for _ in pts]
    m = [F(x, sum(raw)) for x in raw]
    g = moments(pts, m, 13)
    need(g[0] == I and toeplitz(g, 2) == C(1 - g[1].sq()), "T_2 = 1 - |a_2|^2")
    for n in range(1, 7):                                             # formula (2)
        right = O
        for x, mx in zip(pts, m):
            for y, my in zip(pts, m):
                d = x - y
                need(d * d == -(x * y).times(d.sq()), "(x - y)^2 = -|x - y|^2 xy")
                right = right + (power(x * y, n - 1) * d * d).times(mx * my / 2)
        need(hankel(g, 2, n) == right, "formula (2)")
    for q in (2, 3):                                                  # formula (3)
        t = toeplitz(g, q)
        cases = [([pts[i] for i in ix], math.prod(m[i] for i in ix) / math.factorial(q))
                 for ix in tuples(len(pts), q)]
        need(t == C(sum((vandermonde(x).sq() * w for x, w in cases), F(0))), "the formula for T_q")
        need(0 <= t.r <= 1, "0 <= T_q <= 1")
        for n in range(1, 5):
            r = O
            for x, w in cases:
                v, prod = vandermonde(x), I
                for y in x:
                    prod = prod * y
                r = r + (power(prod, n - 1) * v * v).times(w)
            h = hankel(g, q, n)
            need(h == r and h.sq() <= t.sq(), "the formula for H_q(n)")
            count += 1
print(f"3. Formulas (2) and (3) for 60 measures: exact, {count} determinants with |H_q(n)| <= T_q <= 1")

# ---------- 4. equality, and a_2 different from 0 ----------
units = [C(1), C(-1), C(0, 1), C(F(3, 5), F(4, 5)), C(F(-5, 13), F(12, 13))]
for c in units:
    g = reciprocal(p_of([c] + [O] * 17))
    need(all(x == (c if k == 2 else O) for k, x in enumerate(w_of(g))), "z/(1 - c z^2) is in U")
    for n in range(1, 17):
        need(hankel(g, 2, n) == power(c, n).times((-1) ** (n + 1)), "equality for z/(1 - c z^2)")
for q in range(2, 6):
    g = [I if k % q == 0 else O for k in range(24)]                   # z/(1 - z^q)
    for n in range(1, 12):
        need(hankel(g, q, n).sq() == 1, "|H_q(n)| = 1 for z/(1 - z^q)")
g = [I if k % 3 == 0 else O for k in range(12)]
need(hankel(g, 2, 3) == C(-1) and w_of(g)[3] == C(2), "z/(1 - z^3) has H_2(3) = -1 and is not in U")
for b in units:                                                       # f = z/((1 - z)(1 - b z))
    g = reciprocal([I, -(I + b), b] + [O] * 15)
    need(all(x == (-b if k == 2 else O) for k, x in enumerate(w_of(g))), "z/((1 - z)(1 - bz)) is in U")
    for n in range(1, 16):
        need(hankel(g, 2, n) == -power(b, n), "H_2(n) = -b^n")
need(1 / (1 + F(9, 10)) ** 2 < F(1, 2), "Re f(z)/z > 1/2 fails for z/(1 - z)^2")
print("4. Equality for z/(1 - c z^2); the examples z/(1 - z^q) and z/((1 - z)(1 - bz)): as stated")


# ---------- 5. and 6. floating point ----------
def turn():
    return cmath.exp(2j * math.pi * rnd.random())


def series(zeros, c, N, a2=0.0):
    """Coefficients of z/f and f/z, where s is c times the product of (z - w)/(1 - conj(w) z)."""
    s = [c] + [0j] * (N - 1)
    for w in zeros:
        out, last, before = [], 0j, 0j
        for x in s:
            last = w.conjugate() * last + before - w * x
            before = x
            out.append(last)
        s = out
    p = [1 + 0j, -a2 + 0j] + [-s[k - 2] / (k - 1) for k in range(2, N)]
    g = [1 + 0j]
    for k in range(1, N):
        g.append(-sum(p[j] * g[k - j] for j in range(1, k + 1)))
    return p, g


N, top, dets = 42, 0.0, 0
for t in range(500):
    near = t % 2                                                      # every second one: zeros near the circle
    zeros = [(1 - 10 ** -rnd.uniform(1, 4) if near else rnd.random()) * turn() for _ in range(rnd.randint(1, 6))]
    p, g = series(zeros, turn(), N)
    for n in range(1, N - 1):
        top = max(top, abs(g[n - 1] * g[n + 1] - g[n] ** 2))
        dets += 1
    for _ in range(5):                                                # Steps 1 and 2 at points |z| <= 0.6
        z = 0.6 * rnd.random() * turn()
        h = 1 - sum(x * z ** k for k, x in enumerate(p))
        need(abs(h) <= abs(z) ** 2 + 1e-8 and (1 / (1 - h)).real > 0.5, "|h| <= |z|^2 and Re f(z)/z > 1/2")
need(top <= 1 + 1e-9, "|H_2(n)| <= 1 for larger n")
print(f"5. Floating point: 500 Blaschke products, n = 1 to {N - 2}, {dets} determinants, all at most 1")

# 6. A search with a_2 different from 0. The function f(rz)/r is in U if z/f has no zero for |z| <= r. This is
# tested by counting the turns of z/f on the circle |z| = r, at 160 points. The factor r^(2n) belongs to f(rz)/r.
N, R, M = 36, 0.98, 160
grid = [[(R ** k) * cmath.exp(2j * math.pi * j * k / M) for k in range(N)] for j in range(M)]


def value(v, n):
    zeros = [cmath.rect(1 / (1 + math.exp(-v[k])), v[k + 1]) for k in range(2, len(v), 2)]
    p, g = series(zeros, cmath.exp(1j * v[0]), N, v[1])
    on = [sum(x * y for x, y in zip(p, row)) for row in grid]
    turns = sum(cmath.phase(on[j] / on[j - 1]) for j in range(M)) / (2 * math.pi)
    return abs(g[n - 1] * g[n + 1] - g[n] ** 2) * R ** (2 * n) if abs(turns) < 0.5 else -1.0


tested = 0
for n in (2, 3, 4, 5, 6, 8):
    for degree in (1, 2, 3):
        v = [rnd.uniform(-3, 3), rnd.uniform(0.3, 1.5)] + [rnd.uniform(-2, 2) for _ in range(2 * degree)]
        best, step = value(v, n), 0.5
        for _ in range(250):
            u = [x + step * rnd.gauss(0, 1) for x in v]
            u[1] = max(u[1], 0.1)                                     # keep a_2 away from 0
            new = value(u, n)
            need(new <= 1 + 1e-9, "|H_2(n)| above 1 for a function with a_2 not 0; the page says none was found")
            tested += 1
            if new > best:
                v, best, step = u, new, step * 1.3
            else:
                step = max(step * 0.98, 1e-3)
print(f"6. Search with a_2 >= 0.1: {tested} trials, no |H_2(n)| above 1 (a small search, no proof)")
print("ALL TESTS PASS")

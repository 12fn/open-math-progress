"""Checks for "Polynomials under a half circle". Standard Python only (3.9 or later), about five seconds.
Sections 1, 4, 5, 6 are exact (fractions or intervals with outward rounding). Sections 2 and 3 are exact tests with random numbers.
Only the search for good polynomials (Remez algorithm) uses floating point; what it finds is rounded and then tested exactly."""
import math
import random
from fractions import Fraction as F
from math import comb

random.seed(1989)
planted = []


# ---------- polynomials as lists of coefficients, lowest first ----------
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def add(a, b, s=1):
    m = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(m)]


def ev(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


def der(a):
    return [k * c for k, c in enumerate(a)][1:]


def cheb(n):
    a, b = [1], [0, 1]
    for _ in range(n):
        a, b = b, add(mul([0, 2], b), a, -1)
    return a


def comp(p, q):
    r = [0]
    for c in reversed(p):
        r = add(mul(r, q), [c])
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def nonneg(h, a, b, depth=0):
    """True only if h >= 0 on [a, b] is proved: all Bernstein coefficients are >= 0 on each piece."""
    h, a, b = [F(x) for x in h], F(a), F(b)
    n, w = len(h) - 1, b - a
    c = [F(0)] * (n + 1)
    for i, x in enumerate(h):
        if x:
            for k in range(i + 1):
                c[k] += x * comb(i, k) * a**(i - k) * w**k
    if min(sum(c[i] * F(comb(k, i), comb(n, i)) for i in range(k + 1)) for k in range(n + 1)) >= 0:
        return True
    if min(ev(h, a), ev(h, b)) < 0 or depth > 12:
        return False
    m = (a + b) / 2
    return nonneg(h, a, m, depth + 1) and nonneg(h, m, b, depth + 1)


def square_ok(p, c, odd=0):
    """P = c (1-x^2)(1+x)^odd p^2 satisfies P <= sqrt(1-x^2) on [-1,1], that is c^2 (1-x^2)(1+x)^(2 odd) p^4 <= 1."""
    q = mul(p, p)
    h = mul([1, 0, -1], mul(q, q))
    for _ in range(2 * odd):
        h = mul(h, [1, 1])
    return nonneg(add([1], [F(c)**2 * x for x in h], -1), -1, 1)


print("1. The example of degree 18")
p = [0]
for k, c in ((0, 3), (2, 7), (4, 8), (6, 9), (8, 16)):
    p = add(p, [c * x for x in cheb(k)])
assert p == [11, 0, -400, 0, 2192, 0, -3808, 0, 2048]
P = [F(x, 130) for x in mul([1, 0, -1], mul(p, p))]
assert square_ok(p, F(1, 130))
s = ev(der(P), 1)
assert len(P) == 19 and s == -F(1849, 65) and -s > 9 * F(22, 7)
print("   p =", p, " P = (1-x^2)p^2/130, 0 <= P <= sqrt(1-x^2) proved, P'(1) =", s, "=", round(float(s), 4))
print("   9 pi = %.4f, constant 1849/1170 = %.5f, pi/2 = %.5f" % (9 * math.pi, 1849 / 1170, math.pi / 2))
for k in (2, 3):
    q = [x / k for x in comp(P, cheb(k))]
    h = add([1, 0, -1], mul(q, q), -1)          # 1 - x^2 - q^2 = (1-x^2)(...)
    quo, r = [], h[:]
    for i in range(len(h) - 1, 1, -1):
        quo.append(-r[i]); r[i - 2] += r[i]; r[i] = 0
    assert not any(r) and nonneg(quo[::-1], -1, 1) and ev(der(q), 1) == k * s
    print("   lifted by T_%d: degree %d, inequality proved again, P'(1) = %s" % (k, len(q) - 1, ev(der(q), 1)))
planted.append(square_ok(p, F(1, 129)))

print("2. The two formulas for g'(v) and the formula with the extra node (exact, random)")


def rat(a, b):
    return F(random.randint(int(a * 10**4), int(b * 10**4)), 10**4)


for n in range(2, 13):
    nodes = sorted(random.sample(range(5, 200), n - 1))
    u = [F(x, 100) for x in nodes] + [F(2)]
    g = mul([0, 2, -1], [rat(-3, 3) for _ in range(n - 1)])
    A = lambda x: math.prod((1 - x / a for a in u), start=F(1))
    dA = [-1 / a * math.prod((1 - a / b for b in u if b != a), start=F(1)) for a in u]
    v = u[0] * F(random.randint(1, 99), 100)
    L = sum(1 / (a - v) for a in u)
    f1 = -L * ev(g, v) - A(v) * sum(ev(g, a) / ((a - v)**2 * d) for a, d in zip(u, dA))
    f2 = (1 / v - L) * ev(g, v) - A(v) * sum(ev(g, a) * v / (a * (a - v)**2 * d) for a, d in zip(u, dA))
    t = v - 1 / L
    f3 = -ev(g, t) * (v - t) * A(v) / ((t - v)**2 * A(t)) - A(v) * (v - t) * sum(
        ev(g, a) / ((a - v)**2 * (a - t) * d) for a, d in zip(u, dA)) if t not in (0,) + tuple(u) else None
    G = ev(der(g), v)
    assert f1 == G and f2 == G and f3 in (None, G)


def double_node(rng, m):
    """the same three formulas for odd n: the node 2 is double, and its residue is 2g'(2)/((2-v)^2 A''(2))"""
    u = [F(x, 100) for x in sorted(rng.sample(range(5, 200), m))]
    g = mul([0, 2, -1], [F(rng.randint(-50, 50), 7) for _ in range(m + 1)])
    A = [F(1)]
    for a in u + [F(2)] * 2:
        A = mul(A, [1, -1 / a])
    v = u[0] * F(rng.randint(1, 99), 100)
    L, two = sum(1 / (a - v) for a in u + [F(2)] * 2), ev(der(der(A)), F(2))
    rho = 2 * ev(der(g), F(2)) / ((2 - v)**2 * two)
    res = [ev(g, a) / ((a - v)**2 * ev(der(A), a)) for a in u]
    t, G, Av = v - 1 / L, ev(der(g), v), ev(A, v)
    assert two < 0 and G == -L * ev(g, v) - Av * (sum(res) + rho)
    assert G == (1 / v - L) * ev(g, v) - Av * (sum(x * v / a for x, a in zip(res, u)) + rho * v / 2)
    if t not in [F(0)] + u:
        k = [(v - t) / (a - t) for a in u + [F(2)]]
        assert G == -Av * (sum(x * y for x, y in zip(res, k)) + rho * k[-1] + ev(g, t) / ((v - t) * ev(A, t)))


for m in (1, 3, 5, 7, 9):
    double_node(random.Random(m), m)
planted.append(f1 + F(1, 10**6) == G)
print("   degrees 2 to 12: all agree")

print("3. The factors in the estimate are at most 1 (exact, random nodes, v <= u_1/2)")
big, cases = F(0), [0, 0]
for _ in range(4000):
    n = random.randint(2, 9)
    u = sorted(rat(.1, 2) for _ in range(n))
    if len(set(u)) < n:
        continue
    v = u[0] * F(random.randint(1, 50), 100)
    r = [v / a for a in u]
    L = sum(1 / (a - v) for a in u)
    for j in range(n):
        rest = math.prod((1 - r[i] for i in range(n) if i != j), start=F(1))
        if v * L <= 1:
            f = rest * (1 - sum(r[i] / (1 - r[i]) for i in range(n) if i != j))
            cases[0] += 1
        else:
            f = rest / ((1 - r[j]) * (1 + L * (u[j] - v)))
            cases[1] += 1
        big = max(big, f)
assert big <= 1
print("   first case %d times, second case %d times, largest factor %.4f" % (*cases, big))


# ---------- the weighted Chebyshev polynomials (floating point) ----------
def solve(M, y):
    n = len(M)
    M = [row[:] + [y[i]] for i, row in enumerate(M)]
    for i in range(n):
        k = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[k] = M[k], M[i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            for c in range(i, n + 1):
                M[r][c] -= f * M[i][c]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (M[i][n] - sum(M[i][c] * x[c] for c in range(i + 1, n))) / M[i][i]
    return x


def extremal(n):
    """T_n of the page by the Remez algorithm: coefficients for cos kt, contact points and zeros as angles."""
    odd = n % 2
    d = (n - 2 - odd) // 2
    w = lambda t: math.sqrt(math.sin(t) * (1 + math.cos(t))**odd)
    t = [(j * math.pi + 1) / (d + 1 + odd / 2) for j in range(d + 1)]
    G = 60 * (d + 2)
    grid = [math.pi * i / G for i in range(1, G)]
    for _ in range(12):
        c = solve([[math.cos(k * a) for k in range(d + 1)] for a in t], [(-1)**j / w(a) for j, a in enumerate(t)])
        f = lambda a: w(a) * sum(x * math.cos(k * a) for k, x in enumerate(c))
        y = [f(a) for a in grid]
        cut = [0] + [i + 1 for i in range(G - 2) if y[i] * y[i + 1] < 0] + [G - 1]
        assert len(cut) == d + 2
        new = []
        for a, b in zip(cut, cut[1:]):
            m = max(range(a, b), key=lambda i: abs(y[i]))
            lo, hi = grid[m] - math.pi / G, grid[m] + math.pi / G
            lo, hi = max(lo, 1e-9), min(hi, math.pi - 1e-9)
            for _ in range(60):
                x1, x2 = lo + .382 * (hi - lo), lo + .618 * (hi - lo)
                if abs(f(x1)) < abs(f(x2)):
                    lo = x1
                else:
                    hi = x2
            new.append((lo + hi) / 2)
        err, t = max(abs(f(a)) for a in new) - 1, new
        if err < 1e-13:
            break
    zeros = []
    for a, b in zip(t, t[1:]):
        for _ in range(60):
            m = (a + b) / 2
            a, b = (m, b) if f(a) * f(m) > 0 else (a, m)
        zeros.append((a + b) / 2)
    return c, t, zeros


print("4. The largest derivative M_n = |P'(1)| of the extremal polynomials, and the conditions (9) of the proof")
print("     n   M_n        M_n/n     M_n/(n-1)   exact lower bound")
ext = {}
for n in list(range(2, 21)) + [30, 40]:
    c, t, z = ext[n] = extremal(n)
    odd = n % 2
    M = (2 + 2 * odd) * sum(c)**2
    note = ""
    if n <= 17:
        # round, make slightly smaller, and test exactly
        q = [0]
        for k, x in enumerate(c):
            q = add(q, [F(round(x * 10**6), 10**6) * y for y in cheb(k)])
        lam = F(9999, 10000)
        assert square_ok(q, lam, odd)
        m = (2 + 2 * odd) * lam * ev(q, 1)**2
        # (9): 5(n-2)/4 + sqrt(m^2/2 + 4) <= 1.608 m, M_n >= n - 1, and sin(1/(n-1)) >= sqrt(2)/M_n for n >= 3
        rhs = F(1608, 1000) * m - F(5, 4) * (n - 2)
        assert rhs > 0 and m * m / 2 + 4 <= rhs * rhs and m >= n - 1
        a = F(1, n - 1)
        assert n == 2 or (a - a**3 / 6)**2 * m * m >= 2
        note = "M_n > %.3f, (9) holds" % (math.floor(m * 1000) / 1000)
        if n == 9:
            planted.append(square_ok(q, F(1001, 1000), odd))
    print("   %3d  %9.5f   %.5f   %.5f    %s" % (n, M, M / n, M / (n - 1), note))
assert abs(2 * sum(ext[4][0])**2 - 3 * 3**.5) < 1e-9 and abs(4 * sum(ext[3][0])**2 - 16 / 27**.5) < 1e-9
print("   M_2 = 2, M_3 = 16/(3 sqrt 3), M_4 = 3 sqrt 3")

print("5. Upper bounds for the constant c = lim M_n/n (intervals)")
Q = 10**45


class I:
    """interval [a/Q, b/Q] with integers a <= b"""
    def __init__(s, a, b): s.a, s.b = a, b
    def __add__(s, o): return I(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return I(s.a - o.b, s.b - o.a)
    def __mul__(s, o):
        k = [x * y for x in (s.a, s.b) for y in (o.a, o.b)]
        return I(min(k) // Q, -(-max(k) // Q))
    def inv(s):
        assert s.a > 0 or s.b < 0
        k = [F(Q * Q, s.a), F(Q * Q, s.b)]
        return I(math.floor(min(k)), math.ceil(max(k)))
    def __abs__(s): return s if s.a > 0 else I(-s.b, -s.a) if s.b < 0 else I(0, max(-s.a, s.b))
    def lo(s): return s.a / Q
    def hi(s): return s.b / Q


def iv(x):
    x = F(x) * Q
    return I(math.floor(x), math.ceil(x))


def series(x, k):
    """cos (k = 0) or sin (k = 1) of a rational x in [0, 7]: partial sums of the Taylor series enclose the value"""
    x, term, s = F(x), F(1) if k == 0 else F(x), F(0)
    sgn = 1
    while True:
        s += sgn * term
        term = term * x * x / ((k + 1) * (k + 2))
        term = F(math.ceil(term * Q * 1000), Q * 1000)
        k += 2
        sgn = -sgn
        if k > 10 and term < F(1, Q):
            e = term + F(k + 2, Q)               # remainder and the rounding of all terms
            return I(math.floor((s - e) * Q), math.ceil((s + e) * Q))


def atan_inv(m):
    s, k, t = F(0), 0, F(1, m)
    while t > F(1, Q * 100):
        s += (-1)**k * t / (2 * k + 1); k += 1; t /= m * m
    return s


PI = 16 * atan_inv(5) - 4 * atan_inv(239)
PI = I(math.floor(PI * Q) - 5, math.ceil(PI * Q) + 5)
assert abs(PI.lo() - math.pi) < 1e-14


def trigamma(x):
    """sum over k >= 0 of 1/(k+x)^2; the tail is between
    1/m + 1/(2m^2) + 1/(6m^3) - 1/(30m^5) and 1/m + 1/(2m^2) + 1/(6m^3), where m = 60 + x"""
    s = iv(0)
    for k in range(60):
        y = (x + iv(k)).inv()
        s = s + y * y
    y = (x + iv(60)).inv()
    s = s + y + iv(F(1, 2)) * y * y + iv(F(1, 6)) * y * y * y
    return s - I(0, (iv(F(1, 30)) * y * y * y * y * y).b)


def upper(ts):
    """The bound of Theorem 3 for angles 0 < t_1 < ... < t_N < pi, N odd; ts are rationals or intervals (cos, sin, t)."""
    N = len(ts)
    x = [a[0] for a in ts]
    s = iv(0)
    for j in range(N):
        d = ts[j][1] * (iv(1) - x[j]).inv()
        for i in range(N):
            if i != j:
                d = d * (x[j] - x[i]) * (iv(1) - x[i]).inv()
        sigma = ts[j][2] if j % 2 == 0 else iv(2) * PI - ts[j][2]
        s = s + trigamma(sigma * (iv(2) * PI).inv()) * (PI * PI * abs(d)).inv()
    return s * iv(F(1, N))


th = math.acos((2 / 3)**.5) / (2 * math.pi)
tri = lambda x: sum(1 / (k + x)**2 for k in range(200000)) + 1 / (200000 + x - .5)
K4 = (3**.5 / 4 * (tri(th) + tri(.5 - th)) + tri(.75) / 2) / (3 * math.pi**2)
print("   K_4 = %.6f from the closed formula (floating point)" % K4)
half = (iv(0), iv(1), PI * iv(F(1, 2)))
K2 = upper([half])
assert 1.7424537 < K2.lo() and K2.hi() < 1.7424538
print("   K_2  <= %.7f   (one node: the constant of Pierre, Rahman and Schmeisser)" % K2.hi())
bounds = {}
for n, dig in ((4, 4), (10, 4), (40, 5)):
    c, t, z = ext[n]
    ang = [F(round(a * 10**dig), 10**dig) for a in sorted(t + z)]
    assert len(ang) == n - 1 and 0 < ang[0] and ang[-1] < F(31415, 10000) and all(a < b for a, b in zip(ang, ang[1:]))
    K = bounds[n] = upper([(series(a, 0), series(a, 1), iv(a)) for a in ang])
    print("   K_%-2d <= %.6f   (%d nodes with %d decimals)" % (n, K.hi() + 5e-7, n - 1, dig))
assert bounds[40].b * 100000 < 168533 * Q
planted.append(bounds[40].hi() < 1.6852)

print("6. Lower bound for c: F = sqrt(pi/2) (J_0 + e J_1(z)/z) with e = 0.0714")
e = F(714, 10000)
# h(z) = J_0 + e J_1/z = sum (-1)^k (z^2/4)^k/(k!)^2 (1 + e/(2(k+1))); on [0, 2.2] the terms decrease from k = 2 on
h, fact = [], 1
for k in range(9):
    fact *= max(k, 1)
    h += [F((-1)**k, 4**k * fact**2) * (1 + e / (2 * (k + 1))), 0]
h = h[:-1]
top = F(22, 10)
tail = top**18 / (4**9 * math.factorial(9)**2) * (1 + e)
assert tail < F(1, 10**6)
hplus = add(h, [tail])                       # h <= hplus, and |h| <= hplus as h > -1/10 there
pihalf = F(PI.b, 2 * Q)
assert nonneg(add([1], [pihalf * x for x in mul([0, 1], mul(hplus, hplus))], -1), 0, top)
assert nonneg(add(h, [F(1, 10) - tail]), 0, top) and nonneg(add([1], [pihalf * F(1, 100) * x for x in [0, 1]], -1), 0, top)
delta = F(1, 8) - e - e * e
assert delta * top**2 >= F(27, 128) + F(3, 8) * e * e
low = F(PI.a, 2 * Q) * (1 + e / 2)**2
assert low > F(168495, 100000)
print("   z <= 2.2: exact; z >= 2.2: by the estimate in the proof; c >= pi/2 (1 + e/2)^2 = %.6f" % float(low))
print("   so 1.68495 < c < 1.68533")
e2 = F(72, 1000)
h2 = []
for k in range(9):
    h2 += [F((-1)**k, 4**k * math.factorial(k)**2) * (1 + e2 / (2 * (k + 1))), 0]
planted.append(nonneg(add([1], [F(PI.a, 2 * Q) * x for x in mul([0, 1], mul(h2[:-1], h2[:-1]))], -1), 0, top))

assert planted == [False] * 5
print("Planted errors: all %d false statements were recognised" % len(planted))
print("ALL CHECKS PASS")

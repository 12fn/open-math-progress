"""Tests of the formulas and of the main estimates of the proof in paper/paper.pdf. Python standard library only.
No proof depends on this program. Lines with "exact" use fractions; the others use floating point.
At the end each test is run again with a planted error, and has to notice it."""
from fractions import Fraction as Q
from math import pi, sqrt, sin, cos, tan, atan, atan2, acos, asin, exp, log
from random import Random
import cmath

EPS = 1e-9


def bound(m, rho, u=None):
    """(1+rho u)(1+rho^2-rho u/m)^m with the best u"""
    if u is None:
        u = min(1, m * rho / (m + 1))
    return (1 + rho * u) * (1 + rho * rho - rho * u / m) ** m


# ---------------------------------------------------------------- the statements, exact
def two_forms(e=0):
    """B_n = (1+(n-1)rho^2/(n+1))^((n+1)/2) for rho <= (n+1)/(n-1), and (1+rho)(1+rho^2-2rho/(n-1))^((n-1)/2) from there on"""
    k = 0
    for m in range(1, 9):
        n = 2 * m + 1
        for j in range(1, 60):
            rho = Q(j, 20)
            if rho * (n - 1) <= n + 1:
                assert bound(m, rho) == (1 + Q(n - 1 + e, n + 1) * rho ** 2) ** (m + 1)
            if rho * (n - 1) >= n + 1:
                assert bound(m, rho) == (1 + rho) * (1 + rho ** 2 - 2 * rho / (n - 1)) ** m
            for i in range(11):      # u is the best choice in [0,1]
                assert bound(m, rho, Q(i, 10)) <= bound(m, rho)
            k += 1
    return f"both forms of the bound, exact: {k} pairs (n, rho)"


def clunie(e=0):
    """two polynomials of degree 5 that agree at 40 points are equal"""
    for j in range(40):
        r = Q(j, 40)
        f = lambda z: (1 + z) * (1 - z / 2 + z * z) ** 2
        assert (1 + r ** 3) * (1 + r ** 2) / 4 - f(r) / f(Q(1)) == (1 - r) ** 2 * (1 + r) * (1 + r + r * r) / (36 + e)
        # n = 3: derivative of ln(f_u(1)/f_u(r)) at u = 1, f_u = (1+uz)(1-uz+z^2)
        d = Q(1, 2) - 1 - r / (1 + r) + r / (1 - r + r * r)
        assert d == (1 - r) * (3 * r * r - r - 1) / (2 * (1 + r ** 3))
    return "Clunie's guess, degree 5 and degree 3, exact: 40 points each"


def cubic(e=0):
    """n = 3: with sqrt(16-rho^2) the numbers have modulus 1 and the bound (2.4) of Qazi is attained; with sqrt(4-rho^2) not"""
    for j in range(1, 21):
        rho = Q(j, 20)
        for c in (16 + e, 4):
            modulus2 = (rho ** 2 + c - rho ** 2) / 16
            value = (1 - rho * rho / 2 + modulus2 * rho ** 2) * (1 + rho / 2 * rho)
            right = modulus2 == 1 and value == (4 + 4 * rho ** 2 + rho ** 4) / 4 == bound(1, rho)
            assert right == (c != 4)
    return "the extremal cubic of Qazi's Theorem 2.2, exact: 20 values of rho"


# ---------------------------------------------------------------- four numbers on the circle
class G:
    """complex numbers with rational parts"""
    def __init__(s, x, y=0): s.x, s.y = Q(x), Q(y)
    def __add__(s, o): o = g(o); return G(s.x + o.x, s.y + o.y)
    def __sub__(s, o): o = g(o); return G(s.x - o.x, s.y - o.y)
    def __mul__(s, o): o = g(o); return G(s.x * o.x - s.y * o.y, s.x * o.y + s.y * o.x)
    def __truediv__(s, o): o = g(o); d = o.x ** 2 + o.y ** 2; return s * G(o.x / d, -o.y / d)
    __radd__ = __add__
    __rmul__ = __mul__
    def bar(s): return G(s.x, -s.y)


def g(o): return o if isinstance(o, G) else G(o)


def mat(a, b): return [[sum((a[i][k] * b[k][j] for k in range(4)), G(0)) for j in range(4)] for i in range(4)]


def four_sums(e=0):
    """sum of v_j and of v_j z_j over the roots of the quartic, as traces of a companion matrix"""
    rnd, k = Random(1), 0
    while k < 60:
        e1 = G(Q(rnd.randint(-30, 30), 7), Q(rnd.randint(-30, 30), 9))
        rho = Q(rnd.randint(1, 40), 13)
        A = rho + 1 / rho
        a = e1.bar()
        if (a + A).x == (a + A).y == 0:
            continue
        # coefficients of the quartic, from c = 1/(e1+A)
        c = G(1) / (e1 + A)
        q4, q3, q2, q1, q0 = c * rho, c * (1 + rho ** 2) - rho, (c - c.bar()) * rho, G(rho) - c.bar() * (1 + rho ** 2), G(0) - c.bar() * rho
        e4 = q0 / q4
        s = [(G(0) - q3) / q4, q2 / q4, (G(0) - q1) / q4, e4]
        for p, r in ((s[0], e1), (s[1], e4 + 1), (s[2], e4 * a), (e4, (G(0) - (e1 + A)) / (a + A))):
            assert (p.x, p.y) == (r.x, r.y)
        # y_j = conj(z_j) are the roots of y^4 - b1 y^3 + b2 y^2 - b3 y + b4
        b = [t.bar() for t in s]
        M = [[G(0)] * 4 for _ in range(4)]
        for i in range(3):
            M[i + 1][i] = G(1)
        for i, t in enumerate((G(0) - b[3], b[2], G(0) - b[1], b[0])):
            M[i][3] = t
        I = [[G(int(i == j)) for j in range(4)] for i in range(4)]
        lin = lambda t: [[I[i][j] * t - M[i][j] for j in range(4)] for i in range(4)]
        P = mat(lin(a + rho), lin(a + 1 / rho))        # v_j = rho e4 y_j (a+rho-y_j)(a+1/rho-y_j)
        tr = lambda m: sum((m[i][i] for i in range(4)), G(0))
        s0, s1 = tr(mat(M, P)) * e4 * rho, tr(P) * e4 * rho      # v_j z_j has no factor y_j
        x, y = e1.x, e1.y
        assert (s0.x, s0.y) == (2 * rho * x, 0)
        assert s1.x == -rho * ((3 + e) * (x * x + y * y + A * x) + 4 * (A + x) ** 2 / ((A + x) ** 2 + y * y))
        if x >= 0:
            assert s0.x + s1.x < 0
        k += 1
    return f"four values: coefficients and both sums, exact: {k} cases"


def roots4(p):
    z = [(0.4 + 0.9j) ** k for k in range(4)]
    for _ in range(200):
        for i in range(4):
            d = 1
            for j in range(4):
                if j != i:
                    d *= z[i] - z[j]
            v = 0
            for t in p:
                v = v * z[i] + t
            z[i] -= v / p[0] / d
    return z


def four_values(e=0):
    """whenever all four roots lie on the circle, one of the four triples can be improved"""
    rnd, k = Random(2), 0
    for _ in range(9000):
        rho, c = exp(rnd.gauss(0, 0.5)), cmath.rect(exp(rnd.uniform(-2, 2)), rnd.uniform(0, 2 * pi))
        d = c.conjugate()
        z = roots4([c * rho, c * (1 + rho ** 2) - rho, rho * (c - d), rho - d * (1 + rho ** 2), -d * rho])
        if max(abs(abs(t) - 1) for t in z) > 1e-7 or min(abs(z[i] - z[j]) for i in range(4) for j in range(i)) < 1e-3:
            continue
        for t in z:      # they are the zeros of the derivative of ln|1+rho z| - Re(c z)
            assert abs((1j * t * (rho / (1 + rho * t) - c)).real) < 1e-5
        v = []
        for j in range(4):
            t = z[:j] + z[j + 1:]
            s, pr = sum(t).conjugate(), t[0] * t[1] * t[2]
            w = pr * (s + rho) * (1 + rho * s)
            assert abs(w.imag) < 1e-5 * (1 + abs(w))
            v.append(w.real)
        assert (min(v) < 0) != bool(e)
        k += 1
    assert k > 1000
    return f"four values: one of the four numbers v_j is negative in {k} random cases"


# ---------------------------------------------------------------- one number inside the disc
def arg_sum(rho, z0, z): return (z - z0) * (z + rho) / (1 + rho * z0)


def solutions(e=0):
    """number of solutions z of (7) in the paper, and the sign of F' at them"""
    rnd, most = Random(3), {"rho<1": 0, "rho>1": 0}
    three = 0
    for _ in range(1500):
        big = rnd.random() < 0.7
        rho = 1 + rnd.random() ** 3 * 0.6 if big else rnd.uniform(0.05, 0.999)
        z0 = cmath.rect(0.98 * sqrt(rnd.random()), rnd.uniform(0, 2 * pi))
        N = 1500
        h = [arg_sum(rho, z0, cmath.exp(2j * pi * (k + 0.5) / N)) for k in range(N)]
        sol = [k for k in range(N) if h[k].imag * h[k - 1].imag < 0 and h[k].real < 0 and h[k - 1].real < 0]
        up = [h[k].imag < h[k - 1].imag for k in sol]        # near the negative axis F increases where the imaginary part falls
        key = "rho>1" if big else "rho<1"
        most[key] = max(most[key], len(sol))
        if len(sol) == 3:
            three += 1
            assert sum(up) == 2
        else:
            assert all(up)
    assert most == {"rho<1": 2 + e, "rho>1": 3} and three > 20
    return f"one number inside: at most 2 solutions for rho<1, at most 3 for rho>1 ({three} times), and then F' has the signs +,-,+"


def H(nu, rho): return atan(sin(nu) / (rho - cos(nu)))


def three_values(e=0):
    """rho > 1: every estimate of the position argument, and the size of the final contradiction"""
    rnd, k, margin = Random(4), 0, 9
    while k < 60000:
        m = rnd.choice((2, 2, 2, 3, 4, 8, 30))
        C = rnd.random() / (2 * m)      # 1 > X > 2mC
        S, phi = sqrt(1 - C * C), acos(C)
        w = rnd.uniform(0, 1) * phi
        X, Y = (2 * m - 1) * C + cos(w), S - sin(w)
        if X * X + Y * Y >= 1:
            continue
        k += 1
        chi = atan(3 * C / S)
        assert C < 1 / 4 and w > pi / 6 + chi + e - EPS
        rho = 1 + 2 * C * rnd.random()
        top = (rho * rho + 3) / (4 * rho)
        assert top >= (1 + C + C * C) / (1 + 2 * C) - EPS and top > cos(pi / 6)
        nu = rnd.choice((-1, 1, 1)) * acos(top) * rnd.random() ** 0.3
        b = w - nu
        xi, al = atan(Y / X), atan((S + Y) / (C + X))
        th = b + xi
        z0 = cmath.rect(abs(complex(X, Y)), -th)
        z1, z3, z2 = -cmath.exp(-1j * (b + phi)), -cmath.exp(1j * (phi - b)), -cmath.exp(1j * nu)
        assert abs(z0 + m * z1 + (m - 1) * z3 + z2) < EPS
        assert 0 < b < 2 * pi / 3 and 0 < th < 2 * pi / 3 and xi <= pi / 4 - w / 2 + EPS
        kappa = -cmath.phase(1 + rho * z0)
        assert 0 < kappa < th - H(pi - th, rho)
        # the left side of (7) at z1 has the argument pi - b - al + H(phi+b) + kappa
        assert abs(cmath.phase(arg_sum(rho, z0, z1) / cmath.exp(1j * (pi - b - al + H(phi + b, rho) + kappa)))) < 1e-7
        assert al > phi / 2 and tan(al - xi) > 0.37
        assert abs(tan(al - xi) - (S * X - C * Y) / (X * X + C * X + S * Y + Y * Y)) < 1e-6
        margin = min(margin, al - xi - (H(phi + b, rho) - H(pi - th, rho)))
    assert margin > 0.1
    low = 9
    for j in range(1, 20001):
        C = j / 80000
        x = 0.3 + 1.8 * C
        assert 7 * pi / 72 + atan(3 * C / sqrt(1 - C * C)) - 0.75 * asin(C) > x and 0 < x <= 0.75 + EPS
        assert 1 - cos(x) > 0.47 * x * x > C > C * (1 - C) / (1 + 2 * C)
        low = min(low, x - acos((1 + C + C * C) / (1 + 2 * C)))
    return f"three values, rho>1: {k} positions, no violation; inequality (18) of the paper fails by at least {margin:.3f}, the last inequality holds with {low:.3f} to spare"


# ---------------------------------------------------------------- the last family
def last_family(e=0):
    """|f(rho)| for zeta_0 = s w and w(-s/(2m) +- ib)"""
    rnd, turn, top, k = Random(5), 0, 0, 0
    for _ in range(40000):
        m, rho = rnd.randint(1, 12), exp(rnd.uniform(-3, 3))
        s = 1 if rnd.random() < 0.3 else rnd.random()
        w = cmath.rect(1, rnd.uniform(0, pi))
        t = w.real
        v = abs(1 + rho * s * w) * abs(1 - rho * s * w / m + (rho * w) ** 2) ** m
        assert v <= bound(m, rho) * (1 + EPS)
        N0 = 1 + rho * rho
        l = 1 + (s * rho) ** 2 + 2 * s * rho * t
        q = (N0 - rho * s * t / m) ** 2 - rho ** 2 * (4 - (s / m) ** 2) * (1 - t * t)
        assert abs(v * v / (l * q ** m) - 1) < 1e-6
        k += 1
    for m in list(range(2, 40)) + [1000]:       # s = 1, critical t = -T
        k0 = 1 - 1 / m
        for j in range(1, 2000):
            tau = k0 + (1 - k0) * j / 2000
            r = sqrt(tau * (tau - k0) * 4 * m * m / (2 * m - 1))
            if tau <= r <= 1:
                turn += 1
                rho = (1 - sqrt(1 - r * r)) / r            # 2 rho/(1+rho^2) = r
                T = tau / r
                l, q = 1 - tau, (1 + tau / (2 * m)) ** 2 - r * r * (1 - 1 / (4 * m * m)) * (1 - T * T)
                assert abs(q - l * (1 + (2 * m + e) * tau)) < 1e-6      # it is a critical point
                est = (1 - tau) * exp(tau) / (1 + r) / (1 - r / (2 * m)) ** (2 * m)
                top = max(top, est)
    assert top < 0.992
    return f"last family: {k} cases, never above the bound; s=1, t<0: {turn} critical points, ratio at most {top:.3f}"


# ---------------------------------------------------------------- the theorem itself
def configuration(rnd, n):
    z = [cmath.rect(1 if rnd.random() < 0.6 else rnd.random(), rnd.uniform(0, 2 * pi)) for _ in range(n)]
    return z


def feasible(z):
    c = sum(z) / len(z)
    z = [t - c for t in z]
    h = max(1, max(map(abs, z)))
    return [t / h for t in z]


def theorem(e=0):
    rnd, k, best = Random(6), 0, 9
    for _ in range(60000):
        m = rnd.randint(1, 6)
        n, rho = 2 * m + 1, exp(rnd.uniform(-3, 3))
        u = min(1, m * rho / (m + 1 + e))
        z = [u] + [complex(-u / (2 * m), sqrt(1 - (u / (2 * m)) ** 2))] * m + [complex(-u / (2 * m), -sqrt(1 - (u / (2 * m)) ** 2))] * m
        v = 1
        for t in z:
            v *= abs(1 + rho * t)
        assert abs(sum(z)) < EPS and max(map(abs, z)) < 1 + EPS and abs(v / bound(m, rho) - 1) < EPS
        if rnd.random() < 0.5:
            d = 10 ** rnd.uniform(-4, 0)
            z = [t + d * complex(rnd.gauss(0, 1), rnd.gauss(0, 1)) for t in z]
        else:
            z = configuration(rnd, n)
        z = feasible(z)
        v = 1
        for t in z:
            v *= abs(1 + rho * t)
        assert v <= bound(m, rho) * (1 + EPS)
        best = min(best, 1 - v / bound(m, rho))
        k += 1
    assert best < 1e-4
    return f"the theorem: equality for the stated numbers, and {k} other choices, none above the bound"


# ---------------------------------------------------------------- two radii
def two_radii(e=0):
    """0 < r1 < r2 <= 1, 1/r1 + 1/r2 >= 4: the argument in the remark increases"""
    rnd, k, low = Random(7), 0, 9
    while k < 60000:
        r1, r2 = rnd.random(), rnd.random()
        if not 0.01 < r1 < r2 or 1 / r1 + 1 / r2 < 4 - e:
            continue
        z0 = cmath.rect(1 - rnd.random() ** 3, rnd.uniform(0, 2 * pi))
        zs = -1 / r1 - 1 / r2 - z0
        z = cmath.exp(1j * (cmath.phase(zs) + rnd.gauss(0, 0.5)))
        gg = lambda t: r2 / (1 + r2 * t) - r1 / (1 + r1 * t)
        left = z * (gg(z) - gg(z0))
        right = -(r2 - r1) * r1 * r2 * z * (z - z0) * (z - zs) / ((1 + r1 * z) * (1 + r2 * z) * (1 + r1 * z0) * (1 + r2 * z0))
        assert abs(left - right) < 1e-6 * (1 + abs(left))
        d = (1 + z / (z - z0) + z / (z - zs) - r1 * z / (1 + r1 * z) - r2 * z / (1 + r2 * z)).real
        p = lambda a: abs(1 - abs(a) ** 2) / abs(z - a) ** 2      # P_0, P_1, P_2, P_*
        assert abs(d - 1 - (p(z0) + p(-1 / r1) + p(-1 / r2) - p(zs)) / 2) < 1e-6 * (1 + abs(d))
        low = min(low, d)
        k += 1
    assert low > 0
    return f"two radii with 1/r1+1/r2 >= 4: the argument increases at all {k} points tested, slope at least {low:.3f}"


tests = [(two_forms, 1), (clunie, 1), (cubic, -1), (four_sums, 1), (four_values, 1), (solutions, 1), (three_values, 0.02),
         (last_family, 0.01), (theorem, 0.1), (two_radii, 2.0)]
for test, _ in tests:
    print("ok  ", test(), flush=True)
found = 0
for test, error in tests:
    try:
        test(error)
        print("MISSED: planted error in", test.__name__)
    except AssertionError:
        found += 1
print(f"planted errors found: {found} of {len(tests)}")
print("ALL TESTS PASS" if found == len(tests) else "TESTS FAILED")

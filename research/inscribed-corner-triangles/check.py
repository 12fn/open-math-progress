"""Checks for README.md and PROOF.md. Python 3.9 or later, standard library only.
All decisions are made with fractions. A square root of a fraction is enclosed between two fractions."""
from fractions import Fraction as Q
from math import isqrt
import random

N = 10**60


def root(q):
    """fractions lo, hi with lo <= sqrt(q) <= hi and hi - lo <= 10^-60"""
    q = Q(q)
    n = isqrt(q.numerator * N * N // q.denominator)
    exact = Q(n, N) ** 2 == q
    return Q(n, N), Q(n if exact else n + 1, N)


def d2(P, R):
    return Q(P[0] - R[0])**2 + Q(P[1] - R[1])**2


def area(T):
    P, R, S = T
    return abs((R[0] - P[0]) * (S[1] - P[1]) - (R[1] - P[1]) * (S[0] - P[0])) / Q(2)


def sides2(T):
    return d2(T[1], T[2]), d2(T[2], T[0]), d2(T[0], T[1])


def perimeter(T):
    r = [root(t) for t in sides2(T)]
    return sum(t[0] for t in r), sum(t[1] for t in r)


def power(lo, hi, k):
    return (lo**k, hi**k) if k >= 0 else (hi**k, lo**k)


def FU(T, i, j):
    """enclosure of F^i U^j"""
    lo, hi = power(*perimeter(T), j)
    f = area(T)**i
    return f * lo, f * hi


def on(P, R, t):
    return P[0] + t * (R[0] - P[0]), P[1] + t * (R[1] - P[1])


def four(A, B, C, x, y, z):
    """BX = x*BC, CY = y*CA, AZ = z*AB; returns the inner triangle and the corners at A, B, C"""
    X, Y, Z = on(B, C, x), on(C, A, y), on(A, B, z)
    return (X, Y, Z), (A, Z, Y), (B, X, Z), (C, Y, X)


def minimal(ts, mu):
    """True / False if proved, None if the enclosures overlap"""
    e = mu(ts[0])
    c = [mu(t) for t in ts[1:]]
    if all(t[0] > e[1] for t in c):
        return True
    return False if any(t[1] <= e[0] for t in c) else None


def main():
    # 1. sides 13, division 8 : 5
    y2 = 5 * 5 + 8 * 8 - 5 * 8           # law of cosines, angle 60 degrees
    assert y2 == 49
    inner, corner = (7, 7, 7), (5, 7, 8)
    for e in (Q(1, 100), Q(1, 2), Q(99, 100)):
        assert max(corner) + e * sum(corner) > max(inner) + e * sum(inner)
    assert max(corner) + sum(corner) == max(inner) + sum(inner)      # factor 1: equal
    assert 5 * 8 < 7 * 7 and sum(corner) < sum(inner)                # area and perimeter: the inner triangle is the largest
    assert Q(5 * 8, sum(corner)) < Q(7 * 7, sum(inner))              # inradius: also
    a, b = sum(t**5 for t in corner), sum(t**5 for t in inner)
    assert a > b
    print('1. side 13, divided 8 : 5: inner 7,7,7, corners 5,7,8; longest side + U/2:', max(corner) + sum(corner) / 2, '>',
          max(inner) + sum(inner) / 2, '| sum of fifth powers', a, '>', b)

    # 2. product of the exradii
    A, B, C = (Q(0), Q(0)), (Q(3000), Q(0)), (Q(-600), Q(75))
    ts = four(A, B, C, Q(36, 75), Q(34, 75), Q(35, 75))
    assert ts[0] == ((1272, 36), (-328, 41), (1400, 0))
    fs = [area(t) / area((A, B, C)) * 5625 for t in ts]
    assert fs == [1424, 1435, 1440, 1326] and sum(fs) == 5625
    # the bounds used by hand
    us = [perimeter(t) for t in ts]
    assert us[0][1] < Q(34616, 10) and us[1][0] > 3456 and us[2][0] > 3456 and us[3][0] > 3744
    assert 1424 * Q(34616, 10) < min(1435 * 3456, 1440 * 3456, 1326 * 3744)
    assert minimal(ts, lambda t: FU(t, 1, 1))
    print('2. A=(0,0) B=(3000,0) C=(-600,75) X=(1272,36) Y=(-328,41) Z=(1400,0): areas in 1/5625 of ABC (inner, A, B, C)',
          *fs, '\n   perimeters', *(f'{float(u[0]):.3f}' for u in us), '\n   area times perimeter, corner / inner:',
          *(f'{float(f * u[0] / fs[0] / us[0][0]):.5f}' for f, u in zip(fs[1:], us[1:])))
    for i, j in ((1, 0), (0, 1), (1, -1)):
        assert minimal(ts, lambda t: FU(t, i, j)) is False
    print('   the same triangles are not minimal for F, U and F/U')
    # exradii: product = F s, sum = 4R + rho, on triangles with rational sides
    for a, b, c, f in ((3, 4, 5, 6), (13, 14, 15, 84), (5, 5, 6, 12), (4, 13, 15, 24)):
        s = Q(a + b + c, 2)
        r = [Q(f) / (s - t) for t in (a, b, c)]
        assert s * (s - a) * (s - b) * (s - c) == f * f and r[0] * r[1] * r[2] == f * s
        assert sum(r) == Q(a * b * c, f) + f / s

    # 3. side product, circumradius, sum of the exradii
    A, B, C = (Q(0), Q(0)), (Q(72), Q(0)), (Q(-24), Q(6))
    ts = four(A, B, C, Q(1, 2), Q(2, 3), Q(1, 3))
    assert ts[0] == ((24, 3), (-8, 2), (24, 0))
    prod2 = [s[0] * s[1] * s[2] for s in map(sides2, ts)]
    r2 = [p / (16 * area(t)**2) for p, t in zip(prod2, ts)]
    assert [area(t) for t in ts] == [48, 24, 72, 72]
    assert min(prod2[1:]) > prod2[0] and min(r2[1:]) > r2[0]

    def exsum(t):
        s = sides2(t)
        r, u = root(s[0] * s[1] * s[2]), perimeter(t)
        return r[0] / area(t) + 2 * area(t) / u[1], r[1] / area(t) + 2 * area(t) / u[0]
    assert minimal(ts, exsum)
    print('3. A=(0,0) B=(72,0) C=(-24,6) X=(24,3) Y=(-8,2) Z=(24,0) (inner, A, B, C)\n   squares of the side products', *prod2,
          '\n   circumradius', *(f'{float(root(r)[0]):.2f}' for r in r2), '| sum of the exradii', *(f'{float(exsum(t)[0]):.2f}' for t in ts))

    # 4. shortest side: local minimum, but no minimal configuration
    B, C = (Q(4), Q(3)), (Q(0), Q(0))
    f = lambda x: min(sides2(((x, Q(0)), B, C)))
    assert f(Q(4)) == 9 and all(f(4 + Q(k, 1000)) > 9 for k in range(-999, 4001) if k)
    rng = random.Random(1)

    def rnd():
        while True:
            P = [(Q(rng.randint(-50, 50)), Q(rng.randint(-50, 50))) for _ in range(3)]
            if area(P):
                return P
    for _ in range(3000):
        ts = four(*rnd(), *(Q(rng.randint(1, 99), 100) for _ in range(3)))
        assert min(min(sides2(t)) for t in ts[1:]) <= min(sides2(ts[0]))
    print('4. shortest side of the triangle (x,0),(4,3),(0,0): square at x = 3.9, 4, 4.1:', *(f(Q(t, 10)) for t in (39, 40, 41)),
          '| 3000 random configurations: some corner is never larger')

    # 5. the determinant, and the linear forms against exact configurations
    def forms(a, b, c, i, j):
        k, l, t = Q(c - a, b), Q(a - b, c), Q(b - c, a)
        assert k + l + t == -k * l * t
        m, n = i + Q(j, 2), Q(j, 2)
        return [[2 * e for e in row] for row in ([n * (k + l), -m + n * l, m + n * k], [m + n * l, n * (l + t), -m + n * t],
                                                 [-m + n * k, m + n * t, n * (t + k)])], k * l * t

    def det(M):
        (a, b, c), (d, e, f), (g, h, i) = M
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    cases = 0
    for a in range(2, 9):
        for b in range(2, 9):
            for c in range(abs(a - b) + 1, a + b):
                for i in range(-3, 4):
                    for j in range(-3, 4):
                        M, pr = forms(a, b, c, i, j)
                        assert det(M) == -16 * i * j * (i + j) * pr
                        cases += 1
    print('5. determinant = -16ij(i+j)(product) in', cases, 'cases')

    for a, b, c in ((4, 5, 6), (3, 5, 7), (13, 15, 14)):          # the three relations between the rows
        p, q, r = (Q(a + b + c, 2) - t for t in (a, b, c))
        for (i, j), w in (((1, 0), (1, 1, 1)), ((0, 1), (q * r, r * p, p * q)), ((1, -1), (p, q, r))):
            M, _ = forms(a, b, c, i, j)
            assert all(sum(w[t] * M[t][k] for t in range(3)) == 0 for k in range(3))
        # circumradius: gradient of log(abc/F) with respect to the sides, then the differences of the corners and the inner triangle
        f = 16 * (p + q + r) * p * q * r
        g1, g2, g3 = (Q(1, t) - (2 * t * (a * a + b * b + c * c - 2 * t * t)) / f for t in (a, b, c))
        ca, cb, cc = Q(b * b + c * c - a * a, 2 * b * c), Q(a * a + c * c - b * b, 2 * a * c), Q(a * a + b * b - c * c, 2 * a * b)
        M = []
        for x, y, z in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
            ea, eb, ec = z * cb - y * cc, x * cc - z * ca, y * ca - x * cb
            M.append([g2 * (-y - eb) + g3 * (z - ec), g1 * (x - ea) + g3 * (-z - ec), g1 * (-x - ea) + g2 * (y - eb)])
        assert det(M) == 0
    print('   relations with positive weights for F, U, F/U; determinant 0 for the circumradius in 3 triangles')

    def place(a, b, c):                  # A = (0,0), B = (c,0); C rational only for special sides, so use Heronian triangles
        x = Q(b * b + c * c - a * a, 2 * c)
        h = root(b * b - x * x)
        assert h[0] == h[1]
        return (Q(0), Q(0)), (Q(c), Q(0)), (x, h[0])
    eps, worst = Q(1, 10**15), 0
    for a, b, c in ((13, 15, 14), (13, 4, 15), (17, 25, 28)):
        P = place(a, b, c)
        for i, j in ((1, 0), (0, 1), (1, 1), (1, 2), (2, -1), (1, -3)):
            M, _ = forms(a, b, c, i, j)
            for w in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3)):
                ts = four(*P, *(Q(1, 2) + eps * t for t in w))
                e = FU(ts[0], i, j)[0]
                for row, t in zip(M, ts[1:]):
                    slope = (FU(t, i, j)[0] / e - 1) / eps
                    worst = max(worst, abs(slope - sum(p * q for p, q in zip(row, w))))
    assert worst < Q(1, 10**12)
    print('   linear forms = difference quotients of exact configurations, largest error below 10^-12')

    # 6. minimal configurations next to the midpoints, for many exponents
    def solve(M, v):
        D = det(M)
        return [det([[v[r] if c == k else M[r][c] for c in range(3)] for r in range(3)]) / D for k in range(3)]
    P, found = place(13, 15, 14), []
    for i, j in ((1, 1), (1, 2), (2, 1), (1, 5), (5, 1), (2, -1), (3, -1), (3, -2), (1, -2), (-1, 3), (-1, -1)):
        w = solve(forms(13, 15, 14, i, j)[0], (1, 1, 1))
        t = Q(1, 4) / max(map(abs, w))
        while minimal(four(*P, *(Q(1, 2) + t * e for e in w)), lambda T: FU(T, i, j)) is not True:
            t /= 2
            assert t > Q(1, 10**9)
        found.append(f'F^{i} U^{j}')
    print('6. triangle 13,15,14: minimal configuration found for', ', '.join(found))

    # 7. two equal sides: the second-order number q of PROOF.md, Section 6
    def q(i, j, g):
        return Q(4) / g * (g**4 * (16 * i**3 * j + 28 * i * i * j * j + 12 * i * j**3 + j**4)
                           - g**3 * (20 * i**3 * j + 32 * i * i * j * j + 13 * i * j**3) + g * g * (2 * i * i * j * j + 2 * i * j**3 - j**4)
                           - g * (12 * i**4 + 16 * i**3 * j + 8 * i * i * j * j + 3 * i * j**3) - i**3 * j - i * i * j * j)
    eps, worst, cases = Q(1, 10**12), 0, 0
    for a, b in ((6, 5), (8, 5), (10, 13), (24, 13), (14, 25), (16, 17), (30, 17)):
        h = root(Q(b * b) - Q(a * a, 4))
        assert h[0] == h[1]
        P, g = ((Q(0), h[0]), (Q(-a, 2), Q(0)), (Q(a, 2), Q(0))), Q(a, 2 * b)
        for i, j in ((1, 0), (0, 1), (1, 1), (1, 2), (3, 1), (2, -1), (3, -1), (3, -2)):
            m, n, k = i + Q(j, 2), Q(j, 2), 1 - 2 * g
            w = (m + n * k, m - n * k, m - n * k)
            ts = four(*P, *(Q(1, 2) + eps * t for t in w))
            e = FU(ts[0], i, j)[0]
            v = [FU(t, i, j)[0] / e - 1 for t in ts[1:]]
            v = [x - x * x / 2 for x in v]                      # logarithm, up to third order
            got = ((m - n * k) * v[0] + (m + n * k) * (v[1] + v[2])) / eps**2
            worst, cases = max(worst, abs(got - q(i, j, g))), cases + 1
    assert worst < Q(1, 10**6)
    assert all(q(i, j, Q(t, 100)) < 0 for i in range(1, 8) for j in range(1, 8) for t in range(1, 100))
    print('7. isosceles triangles: second-order number q confirmed in', cases, 'cases; q for F U in the equilateral triangle:', q(1, 1, Q(1, 2)))
    A, B, C = (Q(1, 2), Q(20)), (Q(0), Q(0)), (Q(1), Q(0))
    ts = four(A, B, C, Q(49, 100), Q(47, 100), Q(48, 100))
    assert minimal(ts, lambda t: FU(t, 3, -2))
    e = FU(ts[0], 3, -2)[0]
    print('   base 1, height 20, F^3/U^2, corner / inner:', *(f'{float(FU(t, 3, -2)[0] / e):.5f}' for t in ts[1:]))

    # 8. planted errors: each of these statements is false and must be recognised
    A, B, C = (Q(0), Q(0)), (Q(3000), Q(0)), (Q(-600), Q(75))
    ts = four(A, B, C, Q(36, 75), Q(34, 75), Q(35, 75))
    wrong = [minimal(four(A, B, C, Q(36, 75), Q(35, 75), Q(34, 75)), lambda t: FU(t, 1, 1)),       # two points exchanged
             minimal(four(A, B, C, Q(1, 2), Q(1, 2), Q(1, 2)), lambda t: FU(t, 1, 1)),             # the midpoints
             minimal(ts, lambda t: FU(t, 2, 1)),                                                  # another measure
             sum(t**4 for t in corner) > sum(t**4 for t in inner),                                # fourth powers
             det(forms(4, 5, 6, 1, -1)[0]) != 0, det(forms(4, 4, 6, 1, 1)[0]) != 0]
    assert not any(wrong)
    print('8.', len(wrong), 'planted errors are caught\nALL TESTS PASS')


main()

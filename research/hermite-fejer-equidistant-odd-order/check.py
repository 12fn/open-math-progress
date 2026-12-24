"""Checks for README.md and PROOF.md. Standard Python only. Run: python3 check.py
H = H_{mn} is the polynomial of degree < m(n+1) with H(x_k) = x_k and H'(x_k) = ... = H^(m-1)(x_k) = 0
at the nodes x_k = -1 + 2k/n, k = 0..n. All values of H are exact fractions. The comparison with the formulas uses floats."""
import cmath
import math
from fractions import Fraction as F
from math import comb, cos, e, exp, log, pi, sin, sqrt, tan


def taylor(n, m, k, mm=None):
    """coefficients 0..m-2 of prod_{j != k} ((k - j)/(k + u - j))^mm around u = 0 (mm = m)"""
    mm = mm or m
    p = [sum(F(1, (k - j) ** i) for j in range(n + 1) if j != k) for i in range(m)]
    b = [F(1)]
    for i in range(1, m - 1):                      # log of the product: sum_i (-1)^i mm p_i u^i / i
        b.append(sum((-1) ** v * mm * p[v] * b[i - v] for v in range(1, i + 1)) / i)
    return b[:m - 1]


def D(m, n, y):
    """D(y) = (n/2)(x - H(x)), y = n(1 + x)/2: D(k) = 0, D'(k) = 1, D''(k) = ... = D^(m-1)(k) = 0"""
    if m == 1:
        return F(0)
    if y.denominator == 1 and 0 <= y <= n:
        return F(0)
    P = F(1)
    for j in range(n + 1):
        P *= y - j
    total = F(0)
    for k in range(n + 1):
        u = y - k
        w = F((-1) ** (n - k), math.factorial(k) * math.factorial(n - k))   # 1 / prod_{j != k} (k - j)
        total += w ** m * sum(c * u ** (i + 1 - m) for i, c in enumerate(taylor(n, m, k)))
    return P ** m * total


def err(m, n, x):
    return F(2, n) * D(m, n, F(n) * (1 + x) / 2)


def lg(q):
    return log(abs(q.numerator)) - log(q.denominator) if q else float('-inf')


def hermite(m, n):
    """coefficients of H, from the conditions, by linear algebra (independent of D)"""
    N = m * (n + 1)
    A = []
    for k in range(n + 1):
        t = F(2 * k, n) - 1
        for p in range(m):
            A.append([F(math.perm(i, p)) * t ** (i - p) if i >= p else F(0) for i in range(N)] + [t if p == 0 else F(0)])
    for c in range(N):
        r = next(r for r in range(c, N) if A[r][c])
        A[c], A[r] = A[r], A[c]
        A[c] = [v / A[c][c] for v in A[c]]
        for r in range(N):
            if r != c and A[r][c]:
                q = A[r][c]
                A[r] = [a - q * b for a, b in zip(A[r], A[c])]
    return [row[N] for row in A]


def phi(x):
    return (1 + x) * log(1 + x) + (1 - x) * log(1 - x)


def rho(m, x):
    return m / 2 * phi(x) + m * log(cos(pi / (2 * m)))


def coef(m):
    """a_1..a_r of E(t) = sum a_j sin(2 pi j t), r = (m-1)/2"""
    r = (m - 1) // 2
    return [(-1) ** (j + 1) * comb(2 * r, r + j) / comb(2 * r, r) / (pi * j) for j in range(1, r + 1)]


def E(m, t):
    return sum(a * cmath.sin(2 * pi * j * t) for j, a in enumerate(coef(m), 1))


def integral(m, n, y):
    """P(y)^m Im J / pi by the trapezoidal rule on the line Im t = (n+1) tau"""
    s = (n + 1) * tan(pi / (2 * m)) / 2
    P = lambda t: math.prod(((t - k) / (y - k) for k in range(n + 1)), start=1)
    h, J = 1 / 64, 0
    for i in range(-64 * (n + 40), 64 * (n + 40) + 1):
        t = n / 2 + i * h + 1j * s
        J += h * E(m, t) / P(t) ** m / (t - y)
    return J.imag / pi


def leading(m, n, x):
    """formula (4) of PROOF.md for |x - H| outside [-x_m, x_m]"""
    t = tan(pi / (2 * m))                          # 2 tau
    a = abs(coef(m)[-1])
    q = (abs(x) if n % 2 else t) / (x * x + t * t)
    return (2 * a / (pi * n) * sqrt(2 * pi / (m * n)) * (2 * cos(pi / (2 * m))) ** (m - 1) * (1 - x * x) ** (m / 2)
            * q * abs(sin(pi * n * (1 + x) / 2)) ** m * exp(n * rho(m, x)))


def root(m):
    lo, hi = 0.0, 1.0 - 1e-15
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if rho(m, mid) > 0 else (mid, hi)
    return lo


def show(c):
    return ' '.join(f'{"+" if v > 0 else "-"} {abs(v)} x^{i}' for i, v in enumerate(c) if v)


def main():
    print('1. H by linear algebra')
    for m, n in ((3, 1), (3, 2), (2, 2), (5, 1)):
        print(f'   m = {m}, n = {n}: H = {show(hermite(m, n))}')
    cases = 0
    for m in range(1, 8):
        for n in range(1, 5):
            if m * (n + 1) > 21:
                continue
            c = hermite(m, n)
            for x in (F(1, 7), F(3, 10), F(-5, 9), F(9, 10)):
                assert x - sum(v * x ** i for i, v in enumerate(c)) == err(m, n, x)
                cases += 1
    assert all(err(1, n, F(2, 7)) == 0 for n in range(1, 9))
    print(f'   the formula used below gives the same values in {cases} cases; for m = 1 always H(x) = x')

    print('2. x_m, x_m * 2m/pi, m |log cos(pi/2m)|')
    for m in (3, 5, 7, 9, 21, 101):
        print(f'   m = {m}: {root(m):.8f} {root(m) * 2 * m / pi:.5f} {-m * log(cos(pi / 2 / m)):.6f}')

    print('3. exact |x - H(x)|, the larger one of n and n + 1 for n = 10, 20, 40, 60 (m = 2, 3) or 10, 20, 40')
    table = {}
    for m, xs in ((3, (F(3, 10), F(1, 2), F(7, 10), F(17, 20))), (5, (F(1, 5), F(3, 10), F(1, 2), F(7, 10))),
                  (7, (F(1, 10), F(1, 5), F(3, 10), F(1, 2), F(7, 10))), (2, (F(3, 10), F(7, 10)))):
        for x in xs:
            row = []
            for n in (10, 20, 40, 60) if m < 5 else (10, 20, 40):
                v = max(lg(err(m, n, x)), lg(err(m, n + 1, x)))
                table[m, x, n] = v
                row.append(f'{exp(v):.3g}')
            print(f'   m = {m}, x = {float(x)}: {", ".join(row)} | (m/2) phi = {m / 2 * phi(x):.4f}, '
                  f'true rate {max(0, rho(m, x)) if m % 2 else m / 2 * phi(x):.4f}')

    print('4. inside: n (x - H) against 2 E(n(1+x)/2)')
    for m, n, x in ((3, 41, F(1, 7)), (3, 60, F(2, 7)), (5, 41, F(1, 7)), (7, 31, F(1, 11))):
        a, b = float(n * err(m, n, x)), 2 * E(m, n * (1 + float(x)) / 2).real
        print(f'   m = {m}, n = {n}, x = {x}: {a:.6f} {b:.6f}')
        assert abs(a - b) < 0.02

    print('5. the identity D = E + P^m Im J / pi: largest difference to the exact value')
    worst = 0
    for m in (3, 5, 7):
        for n in (4, 7, 12):
            for x in (F(3, 10), F(-5, 9), F(4, 5)):
                y = F(n) * (1 + x) / 2
                a, b = float(D(m, n, y)), E(m, float(y)).real + integral(m, n, float(y))
                worst = max(worst, abs(a - b) / max(1, abs(a)))
    print(f'   27 cases, below 1e-9: {worst < 1e-9}')
    assert worst < 1e-9

    print('6. outside: exact |x - H| divided by formula (4), n = 22, 23, 40, 41, 82, 83')
    for m, x in ((3, F(6, 7)), (5, F(-5, 7)), (7, F(5, 9))):
        row = []
        for n in (22, 23, 40, 41, 82, 83):
            q = exp(lg(err(m, n, x))) / leading(m, n, float(x))
            row.append(q)
        print(f'   m = {m}, x = {x}:', ' '.join(f'{q:.4f}' for q in row))
        assert abs(row[-1] - 1) < 0.1 and abs(row[-2] - 1) < 0.1

    print('7. alternating sums of cubes of binomial coefficients, C(2N,k)^3 with signs: (3N)!/N!^3 up to the sign')
    for N in range(1, 41):
        s = sum((-1) ** k * comb(2 * N, k) ** 3 for k in range(2 * N + 1))
        assert s == (-1) ** N * math.factorial(3 * N) // math.factorial(N) ** 3
    print('   N = 1..40 agree; N = 2: 1 - 64 + 216 - 64 + 1 = 90, without signs 346')

    print('8. planted errors')
    x, n = F(17, 20), 60
    v = table[3, x, n]
    z = F(6, 7)
    bad = [abs(v - n * 1.5 * phi(x)) < 5,                                  # the conjectured rate
           abs(exp(lg(err(3, 41, z)) - rho(3, z)) / leading(3, 40, float(z)) - 1) < 0.1,   # wrong parity of n
           abs(float(D(3, 7, F(33, 10))) - integral(3, 7, 3.3)) < 1e-9,    # E left out
           hermite(3, 2)[7] == F(16, 8)]
    assert not any(bad)
    print(f'   {len(bad)} planted errors are caught')
    print('ALL TESTS PASS')


main()

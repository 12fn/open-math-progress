"""Checks for README.md and PROOF.md. Standard Python only. Run: python3 check.py (about a second)
Sections 1 to 3 use exact fractions. Sections 4 to 6 use floating point: they illustrate and test, they prove nothing."""
import cmath
import math
import random
from fractions import Fraction as Fr


# ---------- 1. power series ----------
def power_series(p, n, order):
    """The only power series F = y + c_2 y^2 + ... with (E): P(S <= y) = 1 - (1 - F(ry))^n, r = p/n.
    Laplace form: y^j <-> j! z^-j. V belongs to the geometric sum: V = pF + q F*V."""
    q, r = 1 - p, p / n
    c, a, v = [Fr(0), Fr(1)], [Fr(0), Fr(1)], [Fr(0), p]
    for j in range(2, order + 1):
        conv = sum(a[i] * v[j - i] for i in range(1, j))
        # coefficient of y^j in 1 - (1 - F)^n without the linear term n c_j
        tail = [Fr(1)] + [-x for x in c[1:]] + [Fr(0)]
        power = [Fr(1)] + [Fr(0)] * j
        for _ in range(n):
            power = [sum(power[i] * tail[k - i] for i in range(k + 1)) for k in range(j + 1)]
        known = -power[j] * r**j * math.factorial(j)
        a.append((known - q * conv) / (p - n * r**j))
        c.append(a[j] / math.factorial(j))
        v.append(p * a[j] + q * conv)
    return c


def exact():
    # 1. power series
    cases = [(Fr(1, 2), 2), (Fr(1, 3), 2), (Fr(9, 10), 3), (Fr(2, 7), 5), (Fr(1, 2), 1)]
    for p, n in cases:
        assert power_series(p, n, 10) == [Fr(0)] + [Fr((-1)**(k + 1), math.factorial(k)) for k in range(1, 11)]
    print(f"1. power series with F'(0) = 1, order 10: only 1 - exp(-y), for {len(cases)} pairs (p, n)")

    # ---------- 2. examples by hand, p = 1/2, n = 2: the means of X and of 2 min(X1, X2) ----------
    # X uniform on [0, 1]: E X = 1/2, E min = integral of (1 - x)^2 = 1/3
    uniform = Fr(1, 2), 2 * Fr(1, 3)
    coin = Fr(1, 2), 2 * Fr(1, 4)                                   # X = 0 or 1, each with probability 1/2
    coin_zero = Fr(1, 2) * Fr(1, 2) / (1 - Fr(1, 2) * Fr(1, 2)), Fr(3, 4)   # P(sum = 0) and P(min = 0)
    assert uniform[0] != uniform[1] and coin[0] == coin[1] and coin_zero[0] == Fr(1, 3) != coin_zero[1]
    print(f"2. means of X and 2 min: uniform {uniform[0]} {uniform[1]}; coin {coin[0]} {coin[1]},"
          f" but P(sum = 0) = {coin_zero[0]} and P(min = 0) = {coin_zero[1]}")

    # ---------- 3. Lemma 2 and the bounds of Lemma 1 for random laws on 0, 1, 2, ... ----------
    rng = random.Random(1)
    tested = 0
    for _ in range(40):
        w = [rng.randint(0, 5) for _ in range(6)]
        w[rng.randint(1, 5)] += 1
        f = [Fr(x, sum(w)) for x in w]
        p = Fr(rng.randint(1, 9), 10)
        q = 1 - p
        u = []                                                      # u[k] = P(S = k), from u = p f + q f*u
        for k in range(25):
            u.append((p * (f[k] if k < 6 else 0) + q * sum(f[i] * u[k - i] for i in range(1, min(k, 5) + 1))) / (1 - q * f[0]))
        K = [1 - sum(u[:k + 1]) for k in range(25)]
        F = [sum(f[:k + 1]) for k in range(25)]
        for x in range(12):
            for y in range(12):
                # sums are whole numbers, so S > x and a further sum > y give S > x + y + 1
                assert K[x + y] >= K[x + y + 1] >= q * K[x] * K[y]
                tested += 1
        for y in range(25):
            assert p * F[y] <= 1 - K[y] <= p * F[y] / (1 - q * F[y])
    print(f"3. P(S > x + y) >= q P(S > x) P(S > y): {tested} cases with fractions")


# ---------- 4. the wobble near 0 for p = 1/2, n = 2 ----------
LANCZOS = (0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059,
           12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7)


def gamma(z):
    z -= 1
    x = LANCZOS[0] + sum(c / (z + i) for i, c in enumerate(LANCZOS) if i)
    t = z + 7.5
    return cmath.exp(.5 * math.log(2 * math.pi) + (z + .5) * cmath.log(t) - t + cmath.log(x))


assert all(abs(gamma(k + 1) / math.factorial(k) - 1) < 1e-13 for k in range(1, 40))
assert abs(abs(gamma(1 + 2j))**2 - 2 * math.pi / math.sinh(2 * math.pi)) < 1e-15      # |Gamma(1 + ib)|^2 = pi b/sinh(pi b)
P, R, OMEGA = .5, .25, 2 * math.pi / math.log(4)


def wobble(eps, order=36):
    """coefficients c[j][k] of y^(j + i omega k) in the solution with F(y) = y (1 + eps sin(omega log y)) + ..."""
    c = {1: {0: 1 + 0j, 1: eps / 2j, -1: -eps / 2j}}
    a = {1: {k: x * gamma(2 + 1j * OMEGA * k) for k, x in c[1].items()}}
    v = {1: {k: P * x for k, x in a[1].items()}}
    for j in range(2, order + 1):
        s = {k: 0j for k in range(-j, j + 1)}
        square = dict(s)
        for i in range(1, j):
            for k, x in a[i].items():
                for m, y in v[j - i].items():
                    s[k + m] += x * y
            for k, x in c[i].items():
                for m, y in c[j - i].items():
                    square[k + m] += x * y
        a[j], c[j], v[j] = {}, {}, {}
        for k in s:
            g = gamma(j + 1 + 1j * OMEGA * k)
            a[j][k] = (-(1 - P) * s[k] - R**j * g * square[k]) / (P * (1 - R**(j - 1)))
            c[j][k] = a[j][k] / g
            v[j][k] = P * a[j][k] + (1 - P) * s[k]
    return c


def value(c, y):
    if y == 0:
        return 0.
    z = cmath.exp(1j * OMEGA * math.log(y))
    return sum(sum(x * z**k for k, x in d.items()).real * y**j for j, d in c.items())


def survival_min_only(x, eps=.1):
    """p = 1, n = 2: X and 2 min(X1, X2) have the same law for this function, a true survival function"""
    return math.exp(-x * (1 + eps * math.sin(2 * math.pi * math.log2(x)))) if x else 1.


if __name__ == "__main__":
    exact()
    solutions = {eps: wobble(eps) for eps in (0, .1, .01)}
    print("4. p = 1/2, n = 2: P(X > y) for the solution of (E) that starts with y (1 + eps sin(omega log y))")
    print("      y   exp(-y)   eps = 0   eps = 0.01   eps = 0.1   without the sum, eps = 0.1")
    for y in (.1, .25, .5, 1, 1.5, 2, 3, 4, 5):
        s = {eps: 1 - value(c, y) for eps, c in solutions.items()}
        assert abs(s[0] - math.exp(-y)) < 1e-9
        print(f"   {y:4}  {math.exp(-y):8.5f}  {s[0]:8.5f}     {s[.01]:8.5f}    {s[.1]:8.5f}     {survival_min_only(y):8.5f}")
    big = {y: 1 - value(solutions[.1], y) for y in (1.5, 2, 4)}
    assert big[2] > big[1.5] and big[4] < 0
    print("   eps = 0.1: P(X > y) would rise between 1.5 and 2 and be negative at 4. No probability law does this.")
    small = [(y / 10, 1 - value(solutions[.01], y / 10)) for y in range(1, 91)]
    rise = next(y for (y, s), (_, t) in zip(small, small[1:]) if t > s)
    print(f"   eps = 0.01: it falls up to y = {rise} and rises after that")

    # ---------- 5. the same solution, tested in (E) with a grid instead of powers ----------
    steps, end = 800, 4.
    grid = [value(solutions[.1], end * i / steps) for i in range(steps + 1)]
    jumps = [grid[i + 1] - grid[i] for i in range(steps)]
    V, worst = [0.], 0.
    for i in range(1, steps + 1):                                # V = pF + q F*V, trapezoidal rule
        known = sum(jumps[k] * (V[i - k] + V[i - k - 1]) for k in range(1, i)) / 2 + jumps[0] * V[i - 1] / 2
        V.append((P * grid[i] + (1 - P) * known) / (1 - (1 - P) * jumps[0] / 2))
        if i % 4 == 0:
            worst = max(worst, abs(V[i] - 1 + (1 - grid[i // 4])**2))
    assert worst < 1e-4
    print(f"5. the solution with eps = 0.1 put into (E) on a grid with {steps} steps: error at most {worst:.0e}")

    # ---------- 6. without the random sum the wobble is allowed ----------
    points = [survival_min_only(i / 500) for i in range(1, 6001)]
    assert all(s > t > 0 for s, t in zip(points, points[1:]))
    assert all(abs(survival_min_only(i / 500)**2 - survival_min_only(i / 250)) < 1e-12 for i in range(1, 3000))
    print("6. without the sum (p = 1, n = 2), eps = 0.1: P(X > y) falls everywhere, and 2 min(X1, X2) has the law of X")
    assert all(2 * t - t * t <= 6 * t * (1 - t)**2 + 1e-15 for t in (i / 1000 for i in range(501)))

    # ---------- 7. planted errors ----------
    caught = 0
    wrong = power_series(Fr(1, 2), 2, 4)
    caught += wrong[2] != Fr(1, 2)                               # the sign of the second coefficient
    caught += abs(1 - value(solutions[.1], 2) - math.exp(-2)) > .03
    caught += max(abs(V[i] - 1 + (1 - grid[i // 4])**3) for i in range(4, steps + 1, 4)) > .01      # n = 3 instead of 2
    caught += any(s <= t for s, t in ((survival_min_only(i / 500, .3), survival_min_only((i + 1) / 500, .3)) for i in range(1, 6000)))
    # Lemma 2 without the factor q is false: X = 5 has P(S > 4) = 1 and P(S > 8) = P(nu >= 2) = q
    caught += not Fr(1, 2) >= 1 * 1
    assert caught == 5
    print("7. 5 planted errors are caught")
    print("ALL TESTS PASS")

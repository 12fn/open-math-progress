"""Checks for refinements.md, the table in README.md and one example in proof.md, section 12.
Python 3 standard library. Part C is exact. The other parts are floating point
and support the text, but prove nothing.

This program uses the definition (19), (21), (22) and the Erlang recursion only.
It shares no code with certify.py or with the referee's programs.
"""
from fractions import Fraction as F
from math import erfc, exp, log, pi, sqrt

K = 2 / sqrt(pi)
C = sqrt(pi / 2)


def need(ok, *what):
    if not ok:
        raise SystemExit("FAILED: " + " ".join(map(str, what)))


def erlang(n, a):
    b = 1.0
    for j in range(1, n + 1):
        b = a * b / (j + a * b)
    return b


def estimates(n, lam, gmax):
    """The IESA estimate for 1, 2, ..., gmax groups."""
    a, out = lam, []
    for _ in range(gmax):
        b = erlang(n, a)
        out.append((lam - a + a * b) / lam)
        a = lam + a * b
    return out


# ---------------------------------------------------------------- part C, exact
ORDER = 8  # series in x = 1/lambda through x^ORDER


def mul(p, q):
    r = [F(0)] * (ORDER + 1)
    for i, s in enumerate(p):
        if s:
            for j in range(ORDER + 1 - i):
                r[i + j] += s * q[j]
    return r


def inv(p):
    r = [1 / p[0]]
    for k in range(1, ORDER + 1):
        r.append(-sum(p[i] * r[k - i] for i in range(1, k + 1)) / p[0])
    return r


def erlang_series(n, y):
    """E(n, a) where 1/a is the series y, from 1/E = sum n(n-1)...(n-i+1) a^-i."""
    total, power, falling = [F(0)] * (ORDER + 1), [F(1)] + [F(0)] * ORDER, 1
    for i in range(min(n, ORDER) + 1):
        total = [t + falling * s for t, s in zip(total, power)]
        power, falling = mul(power, y), falling * (n - i)
    return inv(total)


def ratio_series(n, g):
    one = [F(1)] + [F(0)] * ORDER
    x = [F(0), F(1)] + [F(0)] * (ORDER - 1)
    alpha = one  # A_j = lambda * alpha
    for _ in range(g - 1):
        e = erlang_series(n, mul(x, inv(alpha)))
        alpha = [s + t for s, t in zip(one, mul(alpha, e))]
    e = erlang_series(n, mul(x, inv(alpha)))
    est = [s - t + u for s, t, u in zip(one, alpha, mul(alpha, e))]
    true = erlang_series(g * n, [s / g for s in x])
    return mul(true, inv(est))


def part_c():
    for n in range(1, 10):
        r = ratio_series(n, 2)
        need(r[:6] == [1, 0, 0, 0, 0, 0], "C", n, r)
        need(r[6] == F(-n * n * (n - 1), 16), "C order 6", n, r[6])
        for g in range(3, 9):
            r = ratio_series(n, g)
            coeff = (sum(F(1, i) for i in range(1, g)) + F(2, g) - 2) / g**2
            need(r[:4] == [1, 0, 0, 0] and coeff > 0, "C", n, g)
            need(r[4] == n * n * coeff, "C order 4", n, g, r[4])
    print("C. Exact expansions at heavy load agree for N = 1..9 and G = 2..8.")


# ------------------------------------------------------------------- part A
def part_a():
    print("A. G * (R/K - two-term formula), which should stay bounded:")
    for n, gs in [(1, (10, 100, 1000, 10000, 100000)), (2, (10, 100, 1000, 10000, 100000)),
                  (5, (10, 100, 1000, 10000, 100000)), (30, (10, 100, 1000, 10000)),
                  (1000, (10, 100, 1000))]:
        est, row = estimates(n, float(n), gs[-1]), []
        for g in gs:
            m = n * g
            r = erlang(m, float(m)) / est[g - 1]
            two = 1 - 2 / (3 * C * sqrt(m)) - (3 - 4 / n) * log(g) / (8 * g)
            row.append(g * (r / K - two))
            need(0 < row[-1] < 1, "A", n, g, row[-1])
        print("   N =", n, " ".join("%.3f" % t for t in row), " at G =", *gs)


# ------------------------------------------------------------------- part B
def part_b(top=3000):
    est = [None] + [estimates(n, float(n), top // n) for n in range(1, top + 1)]
    gap = 9.0
    for m in range(3, top + 1):
        # The true loss depends on m only, so the largest ratio is the smallest estimate.
        other = min(est[n][m // n - 1] for n in range(2, m + 1) if m % n == 0)
        gap = min(gap, other / est[1][m - 1] - 1)
    need(gap > 1e-9, "B", gap)
    print("B. Single servers give the largest ratio for every GN from 3 to %d."
          " Smallest relative margin %.2e." % (top, gap))


# ------------------------------------------------------------------- part D
def limit_p(u):
    return 1 / (C * exp(u * u / 2) * erfc(u / sqrt(2))) - u


def limit_test(u):
    p = limit_p(u)
    return log(p * (p + u)) + p * p / 2


def size_test(n, a):
    """log(gamma/beta) of proof.md, section 14, and rho, at the fixed point a."""
    b = erlang(n, a)
    d = n - a * (1 - b)
    return log(b * (1 + d)) - n * (log(1 - d / n) + d / n), 1 - d / n


def bisect(f, lo, hi):
    need(f(lo) > 0 > f(hi), "D bracket")
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return (lo + hi) / 2


def part_d():
    grid = [limit_test(i / 50) for i in range(-400, 250)]
    changes = sum(s * t < 0 for s, t in zip(grid, grid[1:]))
    need(changes == 1, "D sign changes", changes)
    u = bisect(limit_test, -5.0, 0.0)
    kappa = limit_p(u)
    print("D. kappa = %.10f at u = %.10f" % (kappa, u))
    last = 9.0
    for n in (5, 20, 100, 300, 1000, 3000):
        a = bisect(lambda t: size_test(n, t)[0], n - 4.5 * sqrt(n) if n > 25 else n / 1000, float(n))
        value = (1 - size_test(n, a)[1]) * sqrt(n)
        need(0 < kappa - value < last, "D", n, value)
        last = kappa - value
        print("   N = %d: rho_N = %.8f, (1 - rho_N) sqrt(N) = %.4f, times gap to kappa sqrt(N) %.3f"
              % (n, 1 - value / sqrt(n), value, last * sqrt(n)))


# ----------------------------------------------- example in proof.md, section 12
def overload_example():
    """At rho = 2 a ratio is at most 1 + 1/(NG), so finitely many sizes matter."""
    top = 1500  # enough, because 1 + 1/1500 is below both constants found
    true = [0.0] + [erlang(m, 2.0 * m) for m in range(1, top + 1)]
    best = {}
    for n in range(1, top + 1):
        est = estimates(n, 2.0 * n, top // n)
        best[n] = max((true[n * g] / e, g) for g, e in enumerate(est, 1))
    one, many = best[1], max((v[0], n, v[1]) for n, v in best.items() if n > 1)
    need(one[1] == 8 and one[0] > many[0] > 1 + 1 / top, "overload example", one, many)
    print("Overload 2. Best constant %.6f at (N,G) = (1,%d). For N >= 2 it is %.6f at (%d,%d)."
          % (one[0], one[1], many[0], many[1], many[2]))


def table():
    print("Critical load, true blocking and (true blocking) / estimate:")
    for n in (1, 2, 10, 100):
        est = estimates(n, float(n), 100)
        row = []
        for g in (2, 3, 10, 100):
            true = erlang(n * g, float(n * g))
            row.append("G=%d: %.4f %.4f" % (g, true, true / est[g - 1]))
        print("   N =", n, "  ".join(row))
    true, est = erlang(1000, 900.0), estimates(10, 9.0, 100)[-1]
    print("Load 0.9 of capacity, N = 10, G = 100: true %.3g, estimate %.3g, ratio %.1f"
          % (true, est, true / est))


if __name__ == "__main__":
    table()
    part_a()
    part_b()
    part_c()
    part_d()
    overload_example()
    print("PASS refinements")

"""Tests for the page on x_{n+1} = 1 + a x_n^2 / x_{n-1}, 0 < a < 1. Standard library only.

V(x, y) = 1/x + (1-a) ln x + a (x/y - ln(x/y)),   x = x_n, y = x_{n-1}

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import random
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 50
getcontext().Emax = 10 ** 9
getcontext().Emin = -10 ** 9


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def step(a, x, y):
    return 1 + a * x * x / y


# V is kept in two parts: a number, and the coefficients of ln x and ln y.
def parts(a, x, y):
    return 1 / x + a * x / y, (1 - a - a, a)


def V(a, x, y):
    r, (p, q) = parts(a, x, y)
    return r + p * x.ln() + q * y.ln()


def short(v, digits=4):
    return f"{v:.{digits}f}"


# 1. The example of the page: a = 1/2, start 1, 2. Here V = 1/x + x/(2y) + (ln y)/2.
a = F(1, 2)
xs = [F(1), F(2)]
while len(xs) < 6:
    xs.append(step(a, xs[-1], xs[-2]))
need(xs[:5] == [1, 2, 3, F(13, 4), F(265, 96)], "terms of the example")
need(step(a, F(2), F(2)) == 2, "equilibrium of the example")
dec = lambda q: D(q.numerator) / D(q.denominator)
vs = [V(D("0.5"), dec(x), dec(y)) for y, x in zip(xs, xs[1:])]
need(all(v > w for v, w in zip(vs, vs[1:])), "V falls in the example")
rest = V(D("0.5"), D(2), D(2))
need(vs[-1] > rest and rest == 1 + D(2).ln() / 2, "V at rest in the example")
print("example: x =", ", ".join(map(str, xs[:5])), "...")
print("example: V =", ", ".join(map(short, vs)), "... at rest", short(rest))

# 2. The formula for the change of V, exact: the numbers as fractions, the logarithms as coefficients.
random.seed(1)
N = 20000
for _ in range(N):
    a = F(random.randint(1, 99), 100)
    x, y = (F(random.randint(1, 200), random.randint(1, 200)) for _ in range(2))
    z = step(a, x, y)
    t, w = z / x, x * x / (y * z)
    (r1, (p1, q1)), (r0, (p0, q0)) = parts(a, z, x), parts(a, x, y)
    need(r1 - r0 == (1 - a) * (1 - t) + a * (1 - w), "identity, rational part")
    # ln t = ln z - ln x and ln w = 2 ln x - ln y - ln z, coefficients in the order z, x, y
    left = (p1, q1 - p0, -q0)
    right = ((1 - a) - a, -(1 - a) + 2 * a, -a)
    need(left == right, "identity, coefficients of the logarithms")
print("change of V: exact in", N, "random cases")

# 3. Long runs: V never rises, never goes below its value at the equilibrium, and the solution converges.
EPS = D(10) ** -35
for name, lo, hi in (("a < 1/4      ", 0.02, 0.25), ("1/4 <= a < 1 ", 0.25, 0.97)):
    for _ in range(60):
        a = D(repr(round(random.uniform(lo, hi), 6)))
        e = 1 / (1 - a)
        y, x = (D(repr(round(10 ** random.uniform(-4, 4), 9))) for _ in range(2))
        low, v = V(a, e, e), V(a, x, y)
        for _ in range(1500):
            y, x = x, step(a, x, y)
            u = V(a, x, y)
            need(low - EPS <= u <= v + EPS * (1 + abs(v)), "V does not rise and is smallest at rest")
            v = u
        need(abs(x / e - 1) < D(10) ** -6, "convergence")
    print(name, ": 60 runs of 1500 steps, V never rises, all end within 10^-6 of 1/(1-a)")

# 4. Conjecture 5.7: every start lies in a set S_k. M = (1 + sqrt(1-4a))/(2a).
largest = 0
for i in range(300):
    a = D(repr(round(random.uniform(0.02, 0.2499), 6)))
    M = (1 + (1 - 4 * a).sqrt()) / (2 * a)
    need(1 / (1 - a) < 2 <= M, "the equilibrium lies below M")
    y, x = (D(repr(round(10 ** random.uniform(-6, 6), 9))) for _ in range(2))
    s2 = a / x * (a * x * x / y + 1) ** 2 + 1 <= M           # S_2 as printed in Theorem 5.4
    y, x = x, step(a, x, y)                                  # now x = x_1
    k = 1
    while True:
        y, x, k = x, step(a, x, y), k + 1
        if x <= M:
            break
    need(s2 == (k == 2), "S_2 as printed")
    largest = max(largest, k)
print("sets S_k: 300 random starts, each in some S_k; largest k =", largest)
a, x = D("0.2"), D("1.25")                                   # a = 1/5, start at the equilibrium 5/4
M = (1 + (1 - 4 * a).sqrt()) / (2 * a)
need(step(a, x, x) == x and x < M, "the constant solution is in S_2 and not in S_3 as printed")
print("a = 1/5, start 5/4, 5/4: x_2 = 5/4 <", short(M, 3), ", so in S_2 and not in S_3 as printed")

# 5. A solution that climbs very high before it comes back: a = 0.99, start 1, 10, limit 100.
a, y, x = D("0.99"), D(1), D(10)
top, at, last, v = x, 0, 0, V(a, x, y)
for n in range(1, 20001):
    y, x = x, step(a, x, y)
    u = V(a, x, y)
    need(u <= v + EPS * (1 + abs(v)), "V does not rise on the high solution")
    v = u
    if x > top:
        top, at = x, n
    if abs(x / 100 - 1) > D("0.01"):
        last = n
need(top > D(10) ** 100, "height of the high solution")
need(abs(x - 100) < D(10) ** -30, "limit of the high solution")
print(f"a = 0.99, start 1, 10: largest term x_{at} = {top:.2E}; last term more than 1% away from the limit 100: x_{last}")
print("the same solution at n = 20000: within 10^-30 of 100")
print("ALL TESTS PASSED")

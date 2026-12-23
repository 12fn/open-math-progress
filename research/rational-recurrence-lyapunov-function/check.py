"""Tests for the page on one Lyapunov function for a family of rational recurrences. Standard library only.

x_{n+1} = (al + ga x_{n-1}) / (A + B x_n x_{n-1} + C x_{n-1})
V(x, y) = B x y + C (x + y) + al (1/x + 1/y) + (A - ga) ln(x y)

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import random
import sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

getcontext().prec = 40
ONE = D(1)


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def step(p, x, y):                                  # x = x_n, y = x_{n-1}
    al, ga, A, B, C = p
    return (al + ga * y) / (A + B * x * y + C * y)


def rational_part(p, x, y):                         # V without the logarithm
    al, ga, A, B, C = p
    return B * x * y + C * (x + y) + al * (1 / x + 1 / y)


def V(p, x, y):
    return rational_part(p, x, y) + (p[2] - p[1]) * (x * y).ln()


def equilibrium(p):                                 # B u^2 + C u + (A - ga) - al/u increases, so bisection works
    al, ga, A, B, C = p
    lo, hi = D(0), ONE
    while B * hi ** 3 + C * hi ** 2 + (A - ga) * hi < al:
        hi *= 2
    for _ in range(140):
        m = (lo + hi) / 2
        if B * m ** 3 + C * m ** 2 + (A - ga) * m < al:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


# 1. The example of the page: al = 12, ga = A = B = C = 1, start 3, 2. No logarithm, all numbers are fractions.
p = (F(12), F(1), F(1), F(1), F(1))
y, x = F(3), F(2)
xs, vs = [y, x], [rational_part(p, x, y)]
for _ in range(4):
    z = step(p, x, y)
    t = z / y
    y, x = x, z
    xs.append(z)
    vs.append(rational_part(p, x, y))
    need(vs[-1] - vs[-2] == -(t - 1) ** 2 / t, "change of V in the example")
need(xs == [3, 2, F(3, 2), F(7, 3), F(9, 4), F(172, 103)], "terms of the example")
need(vs[:4] == [21, F(41, 2), F(430, 21), F(853, 42)], "values of V in the example")
need(rational_part(p, F(2), F(2)) == 20 and step(p, F(2), F(2)) == 2, "equilibrium of the example")
need((12 * 1 - 1 - 1) ** 2 - 4 * 1 * (1 + 1) == 92, "the example is outside the range proved in 2014")
print("example: x =", ", ".join(map(str, xs)))
print("example: V =", ", ".join(map(str, vs)), "; V at the equilibrium = 20")

# 2. The identity for the change of V, in exact fractions. The logarithms give (A - ga) ln(z/y) on both sides.
random.seed(1)
N = 20000
for _ in range(N):
    al, ga, A, B, C, x, y = (F(random.randint(1, 60), random.randint(1, 60)) for _ in range(7))
    ga, A, C = (random.choice((F(0), u, u)) for u in (ga, A, C))
    p = (al, ga, A, B, C)
    z = step(p, x, y)
    t = z / y
    need(rational_part(p, z, x) - rational_part(p, x, y) == A * (1 - t) + ga * (1 - 1 / t), "identity")
print("identity: exact in", N, "random cases, zeros among gamma, A, C included")

# 3. Long runs with 40 digits: V never rises and never goes below its value at the equilibrium.
EPS = D(10) ** -30


def number(lo, hi):
    return D(repr(round(10 ** random.uniform(lo, hi), 9)))


def run(p, y, x, steps):
    """Run from (x_{-1}, x_0) = (y, x), which may contain zeros; return the last distance from the equilibrium."""
    for _ in range(2):
        need(p[2] + p[3] * x * y + p[4] * y > 0, "denominator")
        y, x = x, step(p, x, y)
    need(x > 0 and y > 0, "positive after two steps")
    e = equilibrium(p)
    low, v = V(p, e, e), V(p, x, y)
    for _ in range(steps):
        y, x = x, step(p, x, y)
        w = V(p, x, y)
        tiny = EPS * (1 + abs(v))
        need(w <= v + tiny, "V does not rise")
        need(w >= low - tiny, "V is smallest at the equilibrium")
        v = w
    return max(abs(x / e - 1), abs(y / e - 1))


def kinds():
    one, zero = ONE, D(0)
    q = lambda: number(-1.5, 1.5)
    yield "#15, Conjecture 4.3 ", lambda: (q(), one, zero, q(), one), lambda p: p[0] * p[3] > 1, False
    yield "#18, Conjecture 7.1 ", lambda: (q(), zero, one, one, q()), lambda p: (p[0] - p[4]) ** 2 > 4, True
    yield "#25, Conjecture 14.1", lambda: (q(), q(), one, q(), one), lambda p: p[1] > p[0] or (p[0] * p[3] - 1 - p[1]) ** 2 >= 4 * p[3] * (1 + p[1]), True


random.seed(2)
for name, make, new, zeros in kinds():
    far = done = 0
    while done < 60:
        p = make()
        if not new(p):                              # only parameters outside the ranges proved before
            continue
        y, x = number(-3, 3), number(-3, 3)
        if zeros and done % 4 == 0:
            y, x = random.choice(((D(0), x), (y, D(0)), (D(0), D(0))))
        if run(p, y, x, 1200) > D(10) ** -6:
            far += 1
        done += 1
    need(far == 0, name + " convergence")
    print(name, ": 60 runs of 1200 steps, V never rises, all end within 10^-6 of the equilibrium")

# 4. The conditions of the theorem are needed.
p = (F(1), F(0), F(0), F(1), F(1))                  # A = gamma = 0: V is constant
y, x = F(1), F(2)
v = rational_part(p, x, y)
for _ in range(8):
    y, x = x, step(p, x, y)
    need(rational_part(p, x, y) == v, "invariant")
print("A = gamma = 0: V stays at", v, "for 8 steps")
p = (F(1), F(0), F(0), F(1), F(0))                  # also C = 0: period three
y, x = F(2), F(3)
z = step(p, x, y)
need(step(p, z, x) == y and step(p, y, z) == x, "period three")
print("A = gamma = C = 0: the values 2, 3, 1/6 repeat")
p = (F(0), F(2), F(1), F(1), F(0))                  # alpha = 0 (and C = 0): period two
need(step(p, F(1, 2), F(2)) == 2 and step(p, F(2), F(1, 2)) == F(1, 2), "alpha = 0")
print("alpha = C = 0, gamma = 2, A = B = 1: the values 2, 1/2 repeat")
print("ALL TESTS PASSED")

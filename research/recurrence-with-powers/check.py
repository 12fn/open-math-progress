"""Tests for the page on x_{n+1} = (alpha + x_n^k) / x_{n-1}^k. Standard library only.

In logarithms, X = ln x_n and Y = ln x_{n-1}, the next value is k (max(X,0) - Y) + eps with |eps| <= c,
c = max(|ln alpha|, ln(1 + alpha)). T is the map without eps, and V(X,Y) = |X| + dist(Y, [0, max(X,0)]).

Every failed test stops the program with a non-zero exit code (no 'assert').
"""
import random
import sys
from fractions import Fraction as F
from math import exp, log, log1p


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


def pos(s):
    return s if s > 0 else 0 * s


def dist(X, Y):                                     # distance from Y to the interval [0, max(X,0)]
    return pos(-Y) + pos(Y - pos(X))


def V(X, Y):
    return abs(X) + dist(X, Y)


def T(k, X, Y):
    return k * (pos(X) - Y), X


def theta(k):                                       # the factor for k > 1
    return min(k, k / (k - 1))


def show(q):
    return str(q) if q.denominator < 1000 else f"{float(q):.4g}"


# 1. The example of the page: alpha = 1, start 1, 1, for k = 1/2, 1, 2.
y, x = 1.0, 1.0
xs = [y, x]
for _ in range(60):
    y, x = x, (1 + x ** 0.5) / y ** 0.5
    xs.append(x)
need(abs(xs[-1] - 1.7549) < 1e-4 and abs(xs[-2] - xs[-1]) < 1e-4, "k = 1/2")
print("k = 1/2:", ", ".join(f"{v:.4g}" for v in xs[:12]), "... after 60 steps", f"{x:.4f}")
for k, count in ((1, 12), (2, 14)):
    xs = [F(1), F(1)]
    while len(xs) < count:
        xs.append((1 + xs[-1] ** k) / xs[-2] ** k)
    print(f"k = {k}  :", ", ".join(map(show, xs)))
    if k == 1:
        need(xs == [1, 1, 2, 3, 2, 1, 1, 2, 3, 2, 1, 1], "k = 1 has period five here")
    else:
        need(xs[2:6] == [2, 5, F(13, 2), F(173, 100)], "k = 2")
        need(xs[8] < 2 ** 12 < xs[9], "k = 2: the tenth number is the first above 4096")
c = log(2)
need(abs(2 * c / (1 - 0.5) ** 2 - 8 * c) < 1e-12, "bound for k = 1/2, alpha = 1 is 2^8")
need(abs(3 * 4 * c / (theta(2) - 1) - 12 * c) < 1e-12, "threshold for k = 2, alpha = 1 is 2^12")

# 2. The map T, in exact fractions.
random.seed(1)
N = 30000


def q():
    return F(random.randint(-60, 60), random.randint(1, 12))


for _ in range(N):
    X, Y = q(), q()
    v = V(X, Y)
    need(v == pos(-X) + pos(-Y) + max(X, Y, F(0)), "the two forms of V")
    need(V(*T(1, X, Y)) == v, "V does not change for k = 1")
    need(max(abs(X), abs(Y)) <= v == V(Y, X), "size and symmetry of V")
    k = F(random.randint(1, 99), 100)
    s = T(k, X, Y)
    need(V(*s) <= (1 - k) * abs(X) + k * v, "one step, k < 1")
    need(V(*T(k, *s)) <= k * (2 - k) * v, "two steps, k < 1")
    k = 1 + F(random.randint(1, 400), 100)
    s = T(k, X, Y)
    need(V(*s) >= v + (k - 1) * dist(X, Y), "one step, k > 1")
    need(V(*T(k, *T(k, *s))) >= theta(k) * v, "three steps, k > 1")
print("map T: exact in", N, "random cases for k < 1 and for k > 1")
for i in range(1, 100):                             # the factors cannot be improved
    k = F(i, 100)
    need(V(*T(k, *T(k, F(1), F(0)))) == k * (2 - k) * V(F(1), F(0)), "k(2-k) is attained")
for i in range(1, 400):
    k = 1 + F(i, 100)
    X, Y = (F(1), F(1)) if k <= 2 else (F(1), (k - 2) / (k - 1))
    need(V(*T(k, *T(k, *T(k, X, Y)))) == theta(k) * V(X, Y), "Theta is attained")
print("map T: the factors k(2-k) and min(k, k/(k-1)) are attained for all k tested")


# 3. The true equation, in logarithms.
def eps(la, k, X):                                  # ln(alpha + e^{kX}) - k max(X,0), without overflow
    top, low = max(la, k * X), min(la, k * X)
    return top + log1p(exp(low - top)) - k * pos(X)


def step(la, k, X, Y):
    return k * (pos(X) - Y) + eps(la, k, X), X


def const(la):                                      # c = max(|ln alpha|, ln(1 + alpha))
    return max(abs(la), pos(la) + log1p(exp(-abs(la))))


for _ in range(1000):                               # the logarithmic form against the equation itself
    al, k, x, y = (exp(random.uniform(-2, 2)) for _ in range(4))
    need(abs(step(log(al), k, log(x), log(y))[0] - log((al + x ** k) / y ** k)) < 1e-9, "logarithmic form")
N = 100000
for _ in range(N):
    la = random.uniform(-1, 1) * random.choice((0.01, 1, 20))
    size = random.choice((0.1, 3, 100))
    X, Y = random.uniform(-size, size), random.uniform(-size, size)
    c, v = const(la), V(X, Y)
    tol = 1e-9 * (1 + v + c)
    k = random.choice((random.uniform(0.001, 1), 1 - random.uniform(0.0001, 0.01)))
    need(abs(eps(la, k, X)) <= c + tol, "size of eps")
    s = step(la, k, X, Y)
    need(V(*step(la, k, *s)) <= k * (2 - k) * v + 2 * c + tol, "two steps of the equation, k < 1")
    k = random.choice((random.uniform(1, 6), 1 + random.uniform(0.0001, 0.01)))
    tol *= 1 + k ** 3
    need(abs(eps(la, k, X)) <= c + tol, "size of eps")
    s = step(la, k, *step(la, k, *step(la, k, X, Y)))
    need(V(*s) >= theta(k) * v - (k + 1) * (k + 2) * c - tol, "three steps of the equation, k > 1")
print("equation: both inequalities hold in", N, "random cases for k < 1 and for k > 1")

# 4. Long runs.
for _ in range(60):
    la, k = random.uniform(-5, 5), random.uniform(0.05, 0.95)
    X, Y = random.uniform(-200, 200), random.uniform(-200, 200)
    bound = 2 * const(la) / (1 - k) ** 2
    cap = max(V(X, Y) + const(la), bound)
    for n in range(6000):
        X, Y = step(la, k, X, Y)
        need(V(X, Y) <= cap * (1 + 1e-9), "bound for all n")
        if n >= 5000:
            need(abs(X) <= bound * (1 + 1e-9), "bound for large n")
print("k < 1: 60 runs of 6000 steps from starts between e^-200 and e^200 end inside the proved interval")
for _ in range(60):
    la, k = random.uniform(-5, 5), random.uniform(1.05, 5)
    limit = (k + 1) * (k + 2) * const(la) / (theta(k) - 1)
    X, Y = random.choice((-1, 1)) * limit * 1.01, random.uniform(-1, 1) * limit
    high = X
    for n in range(100000):
        X, Y = step(la, k, X, Y)
        high = max(high, X)
        if high > 1e6 * (1 + limit):
            break
    need(high > 1e6 * (1 + limit), "unbounded solution")
print("k > 1: 60 runs from starts just outside the threshold R all pass e^(1000000 (1 + R))")

# 5. The remark on k >= 4: x_{n+1} = (alpha + beta x^k + gamma y^k) / (A + C y^k), start y >= 1, x >= m y^2.
for _ in range(20000):
    k = random.choice((4, random.uniform(4, 9)))
    al, ga, A = (random.choice((0.0, exp(random.uniform(-3, 3)))) for _ in range(3))
    be, C = (exp(random.uniform(-3, 3)) for _ in range(2))
    m = max(1.001, (A + C) / be)
    y = exp(random.choice((0.0, random.uniform(0, 2))))
    x = m * y * y * random.choice((1.0, random.uniform(1, 3)))
    z = (al + be * x ** k + ga * y ** k) / (A + C * y ** k)
    need(z >= m * x * x * (1 - 1e-9), "remark on k >= 4")
print("k >= 4: the condition of the remark is inherited in 20000 random cases")
print("ALL TESTS PASSED")

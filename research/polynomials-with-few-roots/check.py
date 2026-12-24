"""Tests for README.md and PROOF.md: polynomials with few distinct roots. Standard Python only, about one second.
Floating-point numbers, so this is a test of the formulas and not a part of the proof (the example in section 1 is exact)."""
from fractions import Fraction as F
from math import atan, cos, exp, log, pi, sin, sqrt, tan
from random import Random
from cmath import exp as cexp

rng = Random(2002)


def h(x, th, w):
    """h of PROOF.md, section 3: twice the slope of u."""
    return sum(b / tan((x - a) / 2) for a, b in zip(th, w))


def u(x, th, w):
    return sum(b * log(2 * abs(sin((x - a) / 2))) for a, b in zip(th, w))


def level(a, b, t, th, w):
    """The point of the arc (a, b) where the decreasing function h takes the value t."""
    lo, hi = a, b
    for _ in range(60):
        m = (lo + hi) / 2
        if m <= lo or m >= hi:
            break
        if h(m, th, w) > t:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def arcs(th):
    return list(zip(th, th[1:] + [th[0] + 2 * pi]))


def sample(r, gap=0.02):
    while True:
        th = sorted(rng.random() * 2 * pi for _ in range(r))
        if r == 1 or min(b - a for a, b in arcs(th)) > gap:
            break
    w = [0.03 + rng.random() ** rng.choice((1, 3)) for _ in range(r)]
    s = sum(w)
    return th, [x / s for x in w]


def mean_of_maxima(th, w):
    v = [(b - a, u(level(a, b, 0, th, w), th, w)) for a, b in arcs(th)]
    return sum(l * m for l, m in v) / (2 * pi), max(m for _, m in v)


print("1. The example (z - 1)^2 (z + 1), exactly")
g = lambda x: (2 - 2 * x) ** 2 * (2 + 2 * x)      # |P|^2 with x = Re z
top = g(F(-1, 3))
# g(-1/3) - g(x) = 8 (x + 1/3)^2 (5/3 - x), compared at four points (both sides have degree 3)
assert all(top - g(F(x)) == 8 * (x + F(1, 3)) ** 2 * (F(5, 3) - x) for x in range(4))
print("   largest |P|^2 =", top, "at Re z = -1/3; the bound is 2^3 = 8:", top > 8)

print("2. The lengths (lemma): the parts with h > t have the total length pi - 2 arctan t")
worst = 0
for r in (1, 2, 3, 5, 8):
    for _ in range(12):
        th, w = sample(r)
        for t in (-2.0, 0.0, 0.3, 1.0, 5.0):
            s = sum(level(a, b, t, th, w) - a for a, b in arcs(th))
            worst = max(worst, abs(s - (pi - 2 * atan(t))))
print("   300 cases, largest error below 1e-9:", worst < 1e-9)

print("3. Formula (5): sum L_k m_k = 1/4 int (sum x_k^2 + sum y_k^2) dt")
worst = 0
N = 200
for r in (1, 2, 3, 4):
    for _ in range(2):
        th, w = sample(r, 0.3)
        s = 0
        for i in range(N):                        # midpoint rule with t = tan(v)
            v = (i + 0.5) / N * pi / 2
            t = tan(v)
            for a, b in arcs(th):
                s += ((level(a, b, t, th, w) - a) ** 2 + (b - level(a, b, -t, th, w)) ** 2) / cos(v) ** 2
        s *= pi / 2 / N / 4
        worst = max(worst, abs(s - 2 * pi * mean_of_maxima(th, w)[0]))
print("   8 cases, largest error below 1e-3:", worst < 1e-3)

print("4. Theorem 2: r * (mean of the maxima) / log 2 is at least 1")
for r in (1, 2, 3, 4, 6, 9):
    low = min(mean_of_maxima(*sample(r))[0] for _ in range(150)) * r / log(2)
    reg = mean_of_maxima([2 * pi * k / r for k in range(r)], [1 / r] * r)
    assert low > 1 - 1e-9 and abs(reg[0] * r / log(2) - 1) < 1e-9 and abs(reg[1] * r / log(2) - 1) < 1e-9
    print(f"   r = {r}: smallest of 150 random cases {low:.4f}, regular r-gon 1.0000")


def biggest(roots, mult, steps=1500):
    """A lower estimate of the maximum of |P| on the unit circle: the best of many points, then a local search."""
    def f(x):
        z = cexp(1j * x)
        return sum(m * log(abs(z - c) + 1e-300) for c, m in zip(roots, mult))
    x = max((2 * pi * i / steps for i in range(steps)), key=f)
    d = 2 * pi / steps
    while d > 1e-9:
        x = max((x - d, x, x + d), key=f)
        d *= 0.6
    return f(x)


print("5. Theorem 1 for random polynomials with roots anywhere: log(M / sqrt|a_0 a_n|) * r / (n log 2)")
for r in (1, 2, 3, 5):
    low = 9
    for _ in range(40):
        roots = [exp(rng.gauss(0, 0.4)) * cexp(2j * pi * rng.random()) for _ in range(r)]
        mult = [rng.randint(1, 6) for _ in range(r)]
        n = sum(mult)
        half = sum(m * log(abs(c)) for c, m in zip(roots, mult)) / 2
        low = min(low, (biggest(roots, mult) - half) * r / (n * log(2)))
    assert low > 1 - 1e-9
    print(f"   r = {r}: smallest of 40 cases {low:.4f}")


def two(p, q):
    return (p + q) * log(2) + (p * log(p) + q * log(q) - (p + q) * log(p + q)) / 2


print("6. Theorem 3: two roots with multiplicities p, q")
for p, q in ((1, 1), (2, 1), (3, 1), (3, 2), (5, 1)):
    b = two(p, q)
    opp = biggest([1, -1], [p, q])
    low = min(biggest([1, cexp(1j * pi * k / 40)], [p, q], 400) for k in range(1, 40))
    assert abs(opp - b) < 1e-9 and low > b
    print(f"   {p}, {q}: bound {exp(b):.4f}, Theorem 1 gives {2 ** ((p + q) / 2):.4f}; opposite roots reach the bound; other angles stay above")

print("7. Planted errors: false statements must fail")
bad = []
th, w = [0.0, 2.0, 3.0], [0.6, 0.2, 0.2]
bad.append(abs(sum(level(a, b, 1.0, th, [0.6, 0.2, 0.3]) - a for a, b in arcs(th)) - pi / 2) > 1e-3)   # weights with sum 1.1
reg = [2 * pi * k / 3 for k in range(3)]
bad.append(mean_of_maxima(reg, [1 / 3] * 3)[0] < 1.01 * log(2) / 3)                                     # constant 1% larger
bad.append(biggest([1, -1], [2, 1]) < two(2, 1) + 0.01)                                                  # Theorem 3 with 1% more
v = [u(level(a, b, 0, [0.0, 0.1], [0.5, 0.5]), [0.0, 0.1], [0.5, 0.5]) for a, b in arcs([0.0, 0.1])]
bad.append(sum(v) / 2 < log(2) / 2)                                                                      # mean without the lengths as weights
print("   recognised:", sum(bad), "of", len(bad))
assert all(bad)
print("ALL CHECKS PASS")

"""Checks for the paper on the Hornich-Hlawka inequality for functions of the norm. Standard library only, one process, a few seconds.
Sections 1, 2, 4 and 5 use exact numbers. Section 3 uses floating point numbers and is only a test. The proofs do not depend on this file."""
import math
import random
import sys
from fractions import Fraction as F


def say(*a):
    print(*a, flush=True)


def caught(name, wrong):
    """A planted error: the test must fail."""
    if wrong:
        sys.exit("planted error not found: " + name)
    say("   planted error found:", name)


rng = random.Random(1)

# ---------------------------------------------------------------- polynomials with integer coefficients
class P:
    def __init__(self, d):
        self.d = {k: v for k, v in d.items() if v}

    def __add__(self, o):
        r = dict(self.d)
        for k, v in o.d.items():
            r[k] = r.get(k, 0) + v
        return P(r)

    def __mul__(self, o):
        r = {}
        for k, v in self.d.items():
            for m, w in o.d.items():
                e = tuple(i + j for i, j in zip(k, m))
                r[e] = r.get(e, 0) + v * w
        return P(r)

    def __neg__(self):
        return P({k: -v for k, v in self.d.items()})

    def __sub__(self, o):
        return self + (-o)

    def __eq__(self, o):
        return self.d == o.d


say("1. Hlawka's identity, expanded with integer coefficients (this is a proof)")
x, y, z, u, p, q, r = (P({tuple(int(i == j) for j in range(7)): 1}) for i in range(7))
frechet = x * x + y * y + z * z + u * u - p * p - q * q - r * r
right = (x + y - p) * (z + u - p) + (y + z - q) * (x + u - q) + (z + x - r) * (y + u - r)
left = (x + y + z + u - p - q - r) * (x + y + z + u)
assert left - right == frechet
say("   delta (a+b+c+d) = the sum of three products, up to the difference of the two sides of Frechet's identity")
caught("one factor changed", left - right + (x + y - p) * (z + u - p) - (x + y - p) * (z + u - q) == frechet)


# ---------------------------------------------------------------- the kernels
def pos(t):
    return t if t > 0 else 0


def kernel(s):
    return lambda t: s * s - pos(s - t)**2


def gap(f, v):
    """The gap for three vectors, given as the list (norms of x, y, z, x+y+z; norms of x+y, y+z, z+x)."""
    return sum(map(f, v[:4])) - sum(map(f, v[4:])) - f(0)


def real(a, b, c):
    return [abs(a), abs(b), abs(c), abs(a + b + c), abs(a + b), abs(b + c), abs(c + a)]


def rat(k=40):
    return F(rng.randint(-k, k), rng.randint(1, 6))


say("2. Lemma 4 for real numbers, with exact fractions")
low, zero = F(1), 0
for _ in range(20000):
    v = real(rat(), rat(), rat())
    s = rng.choice([abs(rat()), rng.choice(v), sum(v[:4]) * F(rng.randint(1, 30), 30)])
    g = gap(kernel(s), v)
    assert g >= 0
    zero += g == 0
say(f"   20000 random cases, no violation; equality in {zero} cases")
caught("min(t, s), which is concave but has no convex derivative",
       all(gap(lambda t, s=s: min(t, s), real(rat(), rat(), rat())) >= 0 for s in range(1, 200)))


# ---------------------------------------------------------------- vectors, floating point
def vectors(n):
    e = [[rng.gauss(0, 1) * math.exp(rng.gauss(0, 1)) for _ in range(n)] for _ in range(3)]
    if rng.random() < 0.4:                                                 # two large vectors, nearly opposite, and a small one
        e[1] = [-i + 0.3 * j for i, j in zip(e[0], e[1])]
        e[2] = [0.3 * i for i in e[2]]
    norm = lambda *w: math.sqrt(math.fsum(sum(c)**2 for c in zip(*w)))     # noqa: E731
    a, b, c = e
    v = [norm(a), norm(b), norm(c), norm(a, b, c), norm(a, b), norm(b, c), norm(c, a)]
    m = max(v)
    return [t / m for t in v]


say("3. Vectors in dimension 2 to 4, floating point")
cases = [vectors(rng.randint(2, 4)) for _ in range(20000)]
worst = min(gap(kernel(s), v) for v in cases for s in [rng.random(), rng.random(), rng.choice(v)])
assert worst > -1e-12
say("   kernels: 60000 random cases, no violation")
good = {"t^0.7": lambda t: t**0.7, "ln(1+t)": math.log1p, "t/(1+t)": lambda t: t / (1 + t), "1-e^(-t)": lambda t: -math.expm1(-t),
        "1-(1-t)_+^3": lambda t: 1 - pos(1 - t)**3, "ln(1+t) - 5 t^2": lambda t: math.log1p(t) - 5 * t * t,
        "1-e^(-t) + 7 t^2": lambda t: -math.expm1(-t) + 7 * t * t}
bad = {"1-(1-t)_+^1.5": lambda t: 1 - pos(1 - t)**1.5, "t^1.5": lambda t: t**1.5, "t^3": lambda t: t**3,
       "1-e^(-t^2)": lambda t: -math.expm1(-t * t), "t^2 - t": lambda t: t * t - t}
for name, f in good.items():
    for k in (0.3, 1, 5):
        assert min(gap(lambda t, f=f, k=k: f(k * t), v) for v in cases) > -1e-10
    say(f"   {name}: 60000 random cases, no violation")
for name, f in bad.items():
    caught(name, min(gap(f, v) for v in cases) > -1e-6)

# ---------------------------------------------------------------- the example of Proposition 6
say("4. The function of Proposition 6, with exact fractions")


def h(t):
    return 5 * t + 4 * kernel(1)(t) - kernel(2)(t)


def ex(t):
    t = F(t)
    return 27 * t - 6 * t * t if t <= 1 else 24 + 3 * t + 2 * t * t - 8 / t if t <= 2 else 15 * t + 8 / t


def mean(s, t):
    """The integral of kappa_s(t u) over 0 <= u <= 1."""
    return s * t - t * t / 3 if t <= s else s * s - F(s)**3 / (3 * t)


def simpson(f, a, b):
    """Exact for polynomials of degree at most 3."""
    return (b - a) / 6 * (f(a) + 4 * f((a + b) / 2) + f(b))


for _ in range(2000):
    t = abs(rat()) / 8 + F(1, 100)
    cuts = [F(0)] + [c for c in (F(1), F(2)) if c < t] + [t]
    assert ex(t) == 6 * (5 * t / 2 + 4 * mean(1, t) - mean(2, t)) == 6 * sum(simpson(h, a, b) for a, b in zip(cuts, cuts[1:])) / t
say("   f(t) = 6 times the mean of h(t u) over 0 <= u <= 1: 2000 values of t")
for _ in range(20000):
    assert gap(h, real(rat(12), rat(12), rat(12))) >= 0
say("   h satisfies the inequality for real numbers: 20000 random cases")
for k in (0.7, 2, 5, 12):
    assert min(gap(lambda t, k=k: float(ex(k * t)), v) for v in cases[:4000]) > -1e-10
say("   f satisfies it for vectors: 16000 random cases, floating point")
third = ex(8) - 3 * ex(7) + 3 * ex(6) - ex(5)
assert third < 0
say(f"   third difference of f at 5, 6, 7, 8: {third} < 0")
caught("4 kappa_1 - kappa_2 without the term 5t",
       all(gap(lambda t: h(t) - 5 * t, real(rat(12), rat(12), rat(12))) >= 0 for _ in range(5000)))
caught("3 kappa_1 instead of 4 kappa_1",
       all(gap(lambda t: h(t) - kernel(1)(t), real(rat(12), rat(12), rat(12))) >= 0 for _ in range(5000)))

# ---------------------------------------------------------------- small examples
say("5. The small examples of the paper, exact")
assert 9 + 16 == 25 and 27 + 64 < 125
assert gap(lambda t: min(t, 1), real(F(1, 2), F(1, 2), F(1, 2))) == F(-1, 2)
say("   min(t, 1) at x = y = z = 1/2: gap -1/2")
assert [gap(lambda t, s=s: min(t, s), real(1, 1, 1)) for s in (1, 2, 3)] == [1, -1, 0]
assert [gap(kernel(s), real(1, 1, 1)) / F(2 * s) for s in (1, 2, 3, 4)] == [F(1, 2), F(1, 4), 0, 0]
say("   the values in the figure at s = 1, 2, 3: min(t, s) gives 1, -1, 0; kappa_s/(2s) gives 1/2, 1/4, 0")
# Theorem 17 of Niculescu for x = y = 1, z = -1 and the square root: 2 + 0 + 0 >= sqrt(3) + 1 is false because 3 > 1
v = [t * t for t in real(1, 1, -1)]
assert sorted(v[4:]) == [0, 0, 4] and sum(v[:3]) == 3 and v[3] == 1 and 3 > (2 - 1)**2
# Proposition 2 of Niculescu for x = 1, y = -1, z = 0 and t^2
v = [t * t for t in real(1, -1, 0)]
assert F(1, 3) * sum(v[:3]) + v[3] == F(2, 3) < F(2, 3) * sum(v[4:]) == F(4, 3)
say("   Theorem 17 and Proposition 2 of Niculescu fail for these real numbers of both signs")
caught("the same test of Proposition 2 for x = y = z = 1", F(1, 3) * 3 + 9 < F(2, 3) * 12)
say("ALL TESTS PASS")

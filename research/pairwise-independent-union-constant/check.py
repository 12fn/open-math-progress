"""Checks for the page. Standard Python only, a few seconds.
Exact fractions unless a line says "float". These are tests, not a proof."""
import itertools
import math
import random
from fractions import Fraction as F
from math import comb, exp, prod

random.seed(20211223)

# bounds for e**-1 and c with exact fractions: e lies between LO and LO + 2/21!
LO = sum(F(1, math.factorial(k)) for k in range(21))
E1 = (1 / (LO + F(2, math.factorial(21))), 1 / LO)          # below and above 1/e
C = tuple(2 / (3 * (1 - x ** 2)) for x in E1)               # below and above c
assert C[1] - C[0] < F(1, 10 ** 15)
c = 2 / (3 * (1 - exp(-2)))
assert C[0] < F(771012, 10 ** 6) < C[0] + F(1, 10 ** 6)     # c = 0.77101...


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def none(ps):
    return prod((1 - p for p in ps), start=F(1))


# 1. the twelve-sided die
def die(names):
    """Each face of the die shows the set of friends who wake up. Returns the two probabilities."""
    n, faces = 5, len(names)
    pr = lambda cond: F(sum(map(cond, names)), faces)
    p = [pr(lambda u: i in u) for i in range(n)]
    assert all(pr(lambda u: i in u and j in u) == p[i] * p[j]
               for i, j in itertools.combinations(range(n), 2))
    assert p == [F(1, 2)] * n
    return pr(bool), 1 - none(p)


faces = list(itertools.combinations(range(5), 3)) + [(), ()]
assert die(faces) == (F(5, 6), F(31, 32)) and F(5, 6) > C[1] * F(31, 32)
assert F(5, 6) / F(31, 32) == F(80, 93)
must_fail(lambda: die(faces[:-1]))
must_fail(lambda: die([(0, 1, 3)] + faces[1:]))
print("1. the twelve-sided die: 5/6 against 31/32, ratio", round(80 / 93, 4))


# 2. a uniformly random set of k + 1 events: the family of the examples
def bunch(n, k):
    """(p, probability of the union); k = 2 is the example of 2021, k = 1 that of 2023."""
    return F(k, n - 1), F(k * n, (k + 1) * (n - 1))


def law_of_sizes(n, w):
    """Exact test of all k-fold probabilities for a law that is uniform given the size.
    w = {size: probability}, sizes above 0. Returns [P(one), P(two), P(three)]."""
    assert all(x >= 0 for x in w.values()) and sum(w.values()) <= 1
    out = []
    for j in (1, 2, 3):
        fixed = set(range(j))
        val = F(0)
        for z, x in w.items():
            sets = list(itertools.combinations(range(n), z))
            val += x * F(sum(fixed <= set(u) for u in sets), len(sets))
        out.append(val)
    return out


for k in (1, 2, 3):
    for n in range(k + 1, 11):
        p, q = bunch(n, k)
        m = law_of_sizes(n, {k + 1: q})
        assert m[0] == p and m[1] == p ** 2
must_fail(lambda: law_of_sizes(8, {3: F(3, 4)})[1] == law_of_sizes(8, {3: F(3, 4)})[0] ** 2)


def ratio(n, k):
    p, q = bunch(n, k)
    return q / (1 - (1 - p) ** n)


for n in range(4, 200):
    assert ratio(n, 2) > C[1]
CP = 1 / (2 * (1 - E1[0]))                                  # just below e/(2(e-1)) = 0.79099
assert [n for n in range(4, 100) if ratio(n, 2) < CP] == list(range(17, 100))
print("2. ratio, sets of two and of three, float:")
for n in (3, 5, 10, 11, 12, 20, 50, 1000):
    print(f"   n = {n:4d}   {float(ratio(n, 1)):.5f}   {float(ratio(n, 2)):.5f}")
better = [n for n in range(3, 400) if ratio(n, 2) < ratio(n, 1)]
assert better == list(range(12, 400))
r1 = lambda n, k: k * n / ((k + 1) * (n - 1)) / -math.expm1(n * math.log1p(-k / (n - 1)))
assert all(r1(n, 2) < r1(n, 1) for n in range(12, 20000))
print("   sets of three are better from n = 12 on (exact to 399, float to 19999)")


# 3. the three-wise independent example
def three(n):
    p = F(2, n - 2)
    full = F(4, (n - 2) ** 2 * (n - 3))
    a = F(4 * (n - 4), (n - 2) ** 3 * (n - 3))
    return p, {3: a * comb(n, 3), n: full}


for n in range(5, 13):
    p, w = three(n)
    assert law_of_sizes(n, w) == [p, p ** 2, p ** 3]
    assert sum(w.values()) == 1 - F((n - 4) ** 2, 3 * (n - 2) ** 2)
    assert sum(w.values()) > C[1] * (1 - (1 - p) ** n)
must_fail(lambda: law_of_sizes(9, {3: three(9)[1][3]})[2] == three(9)[0] ** 3)
p, w = three(100000)
print("3. three-wise independent, n = 5 to 12 exact; float, n = 100000: ratio",
      round(float(sum(w.values())) / -math.expm1(100000 * math.log1p(-float(p))), 5))


# 4. the best possible value for equal probabilities: an exact linear programme
def best_equal(n, p):
    """Smallest P(union) for pairwise independent events with probability p, by all corners.
    The mean over all orders of the events keeps everything, so only the size Z matters."""
    s, t = n * p, n * (n - 1) * p * p                       # E Z and E Z(Z-1)
    best = None
    for x, y in itertools.combinations(range(1, n + 1), 2):
        # corners with Z in {0, x, y}
        wy = (t - (x - 1) * s) / F(y * (y - x))
        wx = (s - y * wy) / x
        if wx >= 0 and wy >= 0 and wx + wy <= 1:
            best = wx + wy if best is None else min(best, wx + wy)
        # corners without the size 0
        for z in range(y + 1, n + 1):
            m1, m2 = s, t + s
            a = (m2 - (y + z) * m1 + y * z) / F((y - x) * (z - x))
            b = (m2 - (x + z) * m1 + x * z) / F((y - x) * (y - z))
            d = 1 - a - b
            if a >= 0 and b >= 0 and d >= 0:
                best = best or F(1)
    return best


def bound(S, k, kappa, Q):
    return S / k + kappa * ((k - 1) * S - S * S + Q)


low = F(1)
for n in range(3, 19):
    values = {}
    for j in range(1, 73):
        p = F(j, 24 * (n - 1))
        if p > 1:
            break
        v = best_equal(n, p)
        # step 2 with the best k gives exactly this value
        assert v == max(bound(n * p, k, F(1, k * (k + 1)), n * p * p) for k in range(1, n + 1))
        values[p] = v / (1 - (1 - p) ** n)
    arg = min(values, key=values.get)
    assert arg * (n - 1) == (1 if n <= 11 else 2)
    assert values[arg] == ratio(n, 1 if n <= 11 else 2) > C[1]
    low = min(low, values[arg])
must_fail(lambda: low >= CP)                                # e/(2(e-1)) is too large
print("4. equal probabilities, n = 3 to 18, grid of 72 values: the exact minimum of P(union)")
print("   is the bound of step 2; the smallest ratio is at p = 1/(n-1) up to n = 11,")
print("   and at p = 2/(n-1) from n = 12 on")

# three events with different probabilities: one free number t = P(all three)
for _ in range(3000):
    p = [F(random.randint(1, 60), 60) for _ in range(3)]
    pq = [p[1] * p[2], p[0] * p[2], p[0] * p[1]]
    t = max([F(0)] + [sum(pq) - pq[i] - p[i] for i in range(3)])
    union = sum(p) - sum(pq) + t
    assert union > C[1] * (1 - none(p))
    S, Q = sum(p), sum(x * x for x in p)
    assert all(bound(S, k, kap, Q) <= union for k in range(1, 5)
               for kap in (F(1, k * (k + 1)), F(1, k * (k - 1)) if k > 1 else F(3)))
print("   three events, 3000 random triples of probabilities: exact minimum above c")

# 5. steps 1 and 2
for _ in range(2000):
    p = [F(random.randint(0, 50), 50) for _ in range(random.randint(1, 8))]
    S, Q = sum(p), sum(x * x for x in p)
    assert 1 - Q <= prod(1 - x * x for x in p)
    assert float(none(p)) >= exp(-S) * float(1 - Q) - 1e-12


def pointwise(k, kappa):
    return all(F(z, k) + kappa * z * (k - z) <= (z > 0) for z in range(80))


for k in range(1, 13):
    ends = (F(1, k * (k + 1)), F(1, k * (k - 1)) if k > 1 else F(5))
    assert all(pointwise(k, a) for a in (*ends, sum(ends) / 2))
    must_fail(lambda: pointwise(k, ends[0] * F(99, 100)))
    if k > 1:
        must_fail(lambda: pointwise(k, ends[1] * F(101, 100)))
print("5. steps 1 and 2: right, and the range of kappa cannot be larger")


# 6. steps 3 to 5
def choice(S, const=c):
    k = max(1, math.ceil(S))
    y = const * exp(-S)
    kappa = max(1 / (k * (k + 1)), y)
    assert y <= kappa and kappa * k * (k - 1) <= 1
    return k, kappa, S / k + kappa * ((k - 1) * S - S * S) - const + y


low = {1: 9.0, 2: 9.0, 3: 9.0, 4: 9.0}
for j in range(1, 40001):
    S = j / 10000
    k, kappa, L = choice(S)
    assert L > -1e-15 and (L > 0 or S == 2.0), S
    low[k] = min(low[k], L / min(S, abs(S - 2)) if S != 2 else 9)
assert all(v > 0.004 for v in low.values()), low
must_fail(lambda: all(choice(j / 1000, 0.7712)[2] >= 0 for j in range(1, 4001)))
print("6. float: L > 0 on 40000 points of (0, 4], except L = 0 at S = 2")
print("   smallest L / min(S, |S - 2|) for k = 1 to 4:", *(f"{v:.4f}" for v in low.values()))

# the numbers of step 5, exact: (value on the page) <= (true value)
c0, c1 = F(7710, 10 ** 4), F(7711, 10 ** 4)
assert c0 < C[0] and C[1] < c1
root = lambda r, a, b: r ** b < E1[0] ** a                  # r < exp(-a/b)
assert root(F(6065, 10000), 1, 2) and root(F(3678, 10000), 1, 1)
assert root(F(2865, 10000), 5, 4) and root(F(497, 10000), 3, 1)
assert F(2232, 10000) ** 2 > E1[1] ** 3
assert E1[1] < F(3679, 10000) and E1[1] ** 3 < F(498, 10000)
assert c0 * F(6065, 10000) > F(4676, 10000) and c0 * F(3678, 10000) > F(2835, 10000)
assert c0 * F(2865, 10000) > F(2208, 10000) and c0 * F(497, 10000) > F(383, 10000)
assert F(2232, 10000) * c1 < F(173, 1000)
m = tuple(x - F(2, 3) for x in C)
assert F(1043, 10000) < m[0] and m[1] < F(1045, 10000)
A = [F(4676, 10000) * F(11, 10) - F(1, 2),
     F(2, 5) - F(2, 25) - c1 + F(2835, 10000) * F(8, 5), F(1, 2) - c1 + F(2835, 10000),
     F(1, 2) - c1 + F(2208, 10000) * F(5, 4) + min(0, F(1, 2) - F(2208, 10000) * F(145, 64)),
     F(8, 10) - c1, 1 - c1 - F(173, 1000), F(1043, 10000) - F(1, 10),
     F(1, 3) - 3 * F(1045, 10000), F(1, 8) - F(1045, 10000),
     F(1, 12) - F(1, 48) - F(1045, 10000) + F(383, 10000) * F(3, 2),
     F(1, 12) - F(1045, 10000) + F(383, 10000),
     F(3, 4) - c1 + F(383, 10000), F(4, 5) - c1,
     F(3, 10) - c1 * F(3679, 10000), F(4, 100) - c1 * F(498, 10000),      # y < 0.3, y < 0.04
     1 + F(8, 5) - F(8, 5) ** 2, F(1, 6) - F(1045, 10000),                 # S > 1.6, m < 1/6
     F(1043, 10000) * F(8, 5) - F(1, 6)]                                   # s < 0.6
assert all(x > 0 for x in A)
# the margins that are named in the text
assert A[1] > F(2, 1000) and A[2] > F(12, 1000) and min(A[9], A[10]) > F(15, 1000)
assert A[11] > F(17, 1000) and A[12] > F(28, 1000)
assert F(1, 2) - c1 + F(2208, 10000) * F(5, 4) >= F(49, 10000)
assert F(1, 2) - F(2208, 10000) * F(145, 64) > -F(3, 10000)
print("   all", len(A), "numerical inequalities of step 5: right, the smallest margin is",
      f"{float(min(A)):.4f}")

# random probabilities, up to 40 events
low = 9
for _ in range(20000):
    n = random.randint(2, 40)
    p = [min(1, random.expovariate(1)) for _ in range(n)]
    s = random.uniform(0.02, 5) / sum(p)
    p = [min(1, x * s) for x in p]
    S, Q = sum(p), sum(x * x for x in p)
    b = max(bound(S, k, 1 / (k * (k + 1)), Q) for k in range(1, 8))
    low = min(low, b / (1 - prod(1 - x for x in p)))
assert c < low
print("   float: 20000 random cases with up to 40 events, smallest ratio", round(low, 4))

# 7. why the number 2
val = [k / ((k + 1) * -math.expm1(-k)) for k in range(1, 60)]
assert min(val) == val[1] and abs(val[1] - c) < 1e-15 and abs(val[0] - math.e / (2 * (math.e - 1))) < 1e-15
print("7. k/((k+1)(1-exp(-k))), k = 1 to 5:", *(f"{v:.5f}" for v in val[:5]))


# 8. the expected maximum: x, y, x+y, x+2y modulo 3 are pairwise independent
def maxima(level):
    dep = [max(level[0][x], level[1][y], level[2][(x + y) % 3], level[3][(x + 2 * y) % 3])
           for x in range(3) for y in range(3)]
    ind = [max(level[i][u[i]] for i in range(4)) for u in itertools.product(range(3), repeat=4)]
    return F(sum(dep), 9), F(sum(ind), 81)


low = F(9)
for _ in range(3000):
    a, b = maxima([[random.choice((0, 0, 1, 2, 5, 20)) for _ in range(3)] for _ in range(4)])
    if b:
        low = min(low, a / b)
assert low > C[1]
print("8. expected maximum of four variables, 3000 cases: smallest ratio", round(float(low), 4))

# 9. a remark: four-wise independence, the limit law at S = 2
assert [2 * F(2, 3) + 5 * F(2, 15), 2 * F(2, 3) + 20 * F(2, 15), 60 * F(2, 15), 120 * F(2, 15)] == [2, 4, 8, 16]
print("9. sizes 0, 2, 5 with 1/5, 2/3, 2/15: ratio, float,", round(0.8 / (1 - exp(-2)), 4))
print("ALL TESTS PASS")

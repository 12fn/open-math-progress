"""Checks for the page. Standard Python only, some seconds.
Powers are computed with 60 or more decimal digits, integer cases exactly. These are tests, not a proof."""
import random
from decimal import Decimal as D
from decimal import getcontext
from fractions import Fraction as F
from math import prod

random.seed(20211225)
getcontext().prec = 60
TINY = D(10) ** -45


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def dec(x):
    return D(x.numerator) / D(x.denominator) if isinstance(x, F) else D(x)


def geo(t):
    return dec(prod(t, start=D(1))) ** (D(1) / len(t))


def big_t(t, p):
    """T = (sum)^p - sum of powers - (n^p - n) G^p"""
    n, p = D(len(t)), dec(p)
    return sum(t) ** p - sum(x ** p for x in t) - (n ** p - n) * geo(t) ** p


def mean(t, p):
    n, p = D(len(t)), dec(p)
    return ((sum(t) ** p - sum(x ** p for x in t)) / (n ** p - n)) ** (1 / p)


def order(t, p):
    """-1, 0, 1 for G < H, G = H, G > H"""
    d = geo(t) - mean(t, p)
    return 0 if abs(d) < TINY * geo(t) else 1 if d > 0 else -1


# 1. the box 1 x 1 x 8
box = [D(1), D(1), D(8)]
assert abs(geo(box) - 2) < TINY and abs(mean(box, 2) ** 2 - D(17) / 3) < TINY
assert 6 * F(17, 3) == 2 * (1 + 8 + 8)
for p in (2, 3, 4):                                       # exact: (S^p - sum)/(n^p - n) >= G^p = 2^p
    assert F(10 ** p - 2 - 8 ** p, 3 ** p - 3) > 2 ** p
print("1. box 1 x 1 x 8: G = 2, H_p for p = -1, 1/2, 5/4, 3/2, 2, 3:",
      *(f"{mean(box, p):.4f}" for p in (F(-1), F(1, 2), F(5, 4), F(3, 2), F(2), F(3))))
# how the sign of T gives the order
for _ in range(300):
    t = [D(random.randint(1, 50)) for _ in range(random.randint(2, 6))]
    if len(set(t)) == 1:
        continue
    for p in (F(-2), F(1, 3), F(7, 5), F(5, 2)):
        s = big_t(t, p)
        assert abs(s) > TINY and order(t, p) == (1 if (s < 0) == (p > 1 or p < 0) else -1)


# 2. random points
def points(n):
    kind = random.randrange(4)
    if kind == 0:                                          # nearly equal
        return [1 + D(random.randint(-9, 9)) / 1000 for _ in range(n)]
    if kind == 1:                                          # spread
        return [D(10) ** random.randint(-6, 3) * random.randint(1, 9) for _ in range(n)]
    if kind == 2:                                          # one large value
        return [D(1)] + [D(10) ** -random.randint(1, 30)] * (n - 1)
    a, b = D(random.randint(1, 99)), D(random.randint(1, 99))
    return [random.choice((a, b)) for _ in range(n)]


def holds(n, p, sign, times=120):
    """is G < H (sign -1) or G > H (sign 1) at all random points that are not constant?"""
    for _ in range(times):
        t = points(n)
        if len(set(t)) > 1 and order(t, p) != sign:
            return False
    return True


count = 0
for n in (3, 4, 5, 8, 15):
    q = F(n, n - 1)
    for p in (q, q + F(1, 1000), q + F(1, 10), F(2), F(5, 2), F(4), F(9)):
        assert holds(n, p, -1)
        count += 1
    for p in (F(-1, 1000), F(-1, 3), F(-1), F(-5, 2), F(-8)):
        assert holds(n, p, 1)
        count += 1
must_fail(lambda: holds(3, F(5, 4), -1))                   # 23 as a claim for all p > 1
must_fail(lambda: holds(3, F(-1), -1))                     # 23 as printed for p < 0
must_fail(lambda: holds(3, F(1, 2), 1))                    # the reverse for 0 < p < 1
print(f"2. {count} pairs (n, p) with p >= n/(n-1) or p < 0, 120 random points each: all right")

# 3. between 0 and n/(n-1): both orders occur. The digits must reach below the small number e.
getcontext().prec = 260
e = D(10) ** -200
for n in (3, 4, 7, 20):
    q = F(n, n - 1)
    for p in (F(1, 100), F(1, 4), F(1, 2), F(9, 10), F(99, 100), 1 + (q - 1) / 100,
              1 + (q - 1) / 2, q - (q - 1) / 10):
        assert order([D(1)] + [e] * (n - 1), p) == 1
        assert order([D(1), D(1)] + [e] * (n - 2), p) == -1
    must_fail(lambda: order([D(1)] + [e] * (n - 1), q + (q - 1) / 10) == 1)
getcontext().prec = 60
t = [D(1), D(1) / 100, D(1) / 100]
assert order(t, F(5, 4)) == 1 and D(3) ** (D(1) / 4) > D(5) / 4
print(f"3. t = (1, 0.01, 0.01), p = 5/4: G = {geo(t):.4f}, H = {mean(t, F(5, 4)):.4f}")
t = [D(1), D(1), D(1) / 10000]
print(f"   t = (1, 1, 0.0001), p = 1/2: G = {geo(t):.4f}, H = {mean(t, F(1, 2)):.4f}")
assert order(t, F(1, 2)) == -1
assert F((F(4) ** -1 - 1 - 1 - F(1, 2)), F(1, 3) - 3) == F(27, 32)
assert abs(mean([D(1), D(1), D(2)], -1) - D(32) / 27) < TINY and F(32, 27) ** 3 < 2
print("   t = (1, 1, 2), p = -1: H = 32/27, G^3 = 2")


# 4. the reduction to two different values, n = 3: same sum, same product, two equal small values
def two_values(t):
    s, pr = sum(t), prod(t, start=D(1))
    lo, hi = D(0), s / 3                                   # a*a*(s - 2a) rises on (0, s/3)
    for _ in range(190):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if mid * mid * (s - 2 * mid) < pr else (lo, mid)
    return [lo, lo, s - 2 * lo]


for _ in range(60):
    t = [D(random.randint(1, 40)) for _ in range(3)]
    u = two_values(t)
    for p in (F(11, 10), F(3, 2), F(3), F(-1), F(-3)):
        d = sum(x ** dec(p) for x in u) - sum(x ** dec(p) for x in t)
        assert (d if p > 1 else -d) > -D(10) ** -40
print("4. n = 3: the sum of powers is largest (p > 1) or smallest (p < 0) at (a, a, b), a <= b")


# 5. the inequality in one variable
def key(n, j, p, y):
    n, j, p, y = map(dec, (n, j, p, y))
    return (j + (n - j) * y) ** (p - 1) - 1 - (n ** (p - 1) - 1) * y ** (p * (n - j) / n)


def key_ok(n, p):
    grid = [F(i, 40) for i in range(1, 40)] + [F(1, 10 ** k) for k in range(2, 12)]
    return all(key(n, j, p, y) > 0 for j in range(1, n) for y in grid)


for n in (3, 4, 6, 11):
    q = F(n, n - 1)
    for p in (q, (q + 2) / 2, F(2), F(21, 10), F(3), F(6), F(-1, 5), F(-2)):
        assert key_ok(n, p)
    # step for p >= 2
    for k in (F(1), F(3, 2), F(4)):
        assert dec(n) ** dec(k) > dec(k) + 1
        for i in range(1, 40):
            u = F(1, n) + (1 - F(1, n)) * F(i, 40)
            assert dec(k * (1 - u)) < dec((k + 1) * F(n - 1, n)) * (1 - dec(u) ** dec(k))
must_fail(lambda: key_ok(3, F(7, 5)))
print("5. the inequality in one variable: right on a grid for n = 3, 4, 6, 11")

# 6. n = 2
for p, sign in ((F(-3), 1), (F(1, 4), 1), (F(3, 4), 1), (F(5, 4), 1), (F(19, 10), 1), (F(21, 10), -1), (F(5), -1)):
    assert holds(2, p, sign)
assert all(order([D(random.randint(1, 99)), D(random.randint(1, 99))], 2) == 0 for _ in range(50))
print("6. n = 2: H_p < G for p < 2, equal for p = 2, G < H_p for p > 2")

# 7. the condition n^(p-1) >= p and nearly equal values


def p0(n):
    n = dec(n)                                             # n^(p-1) - p falls, then it rises
    lo, hi = D(0), 1 + (1 / n.ln()).ln() / n.ln()          # the place of the minimum
    assert n ** (hi - 1) < hi
    for _ in range(150):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if n ** (mid - 1) > mid else (lo, mid)
    return lo


for n in (3, 4, 7):
    for p in (F(-2), F(2, 5), F(9, 10), F(6, 5), F(3)):
        h = [D(random.randint(-9, 9)) / 10 ** 12 for _ in range(n - 1)]
        h.append(-sum(h))
        if any(h):
            want = dec(p) / 2 * (dec(n) ** (dec(p) - 1) - dec(p)) * sum(x * x for x in h)
            assert abs(big_t([x.exp() for x in h], p) / want - 1) < D(10) ** -9
print("7. p0 for n = 3, 4, 5, 10:", *(f"{p0(n):.4f}" for n in (3, 4, 5, 10)))

# 8. the limits p -> 0 and p -> 1
for _ in range(40):
    t = [D(random.randint(1, 30)) for _ in range(random.randint(3, 6))]
    n = len(t)
    h0 = (n * geo(t) ** n / sum(t)) ** (D(1) / (n - 1))
    assert abs(mean(t, F(1, 10 ** 15)) / h0 - 1) < D(10) ** -12 and h0 <= geo(t) * (1 + TINY)
    h1 = (sum(t) * sum(t).ln() - sum(x * x.ln() for x in t)) / (n * D(n).ln())
    assert abs(mean(t, 1 + F(1, 10 ** 15)) / h1 - 1) < D(10) ** -12
print("8. the limits for p -> 0 and p -> 1: right")
print("ALL TESTS PASS")

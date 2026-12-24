"""Parts 1 to 3: tests of the computations in the proof for n >= 8k, in exact fractions.
Part 4 is a part of a proof: the inequalities for the remark on n >= 7.4k."""
import random
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt


def ff(x, j):
    r = 1
    for i in range(j):
        r *= x - i
    return r


# 1. Formula (6) for E g_2^2. The moment formulas give rational functions of n and k. After multiplication with
#    n^2 (n-1)^2 (n-2)^2 (n-3) both sides are polynomials of degree at most 4 in k and at most 9 in n (each term of
#    the left side is such a polynomial). Agreement for 5 values of k and 10 of n would prove the identity.
def left(n, k):
    p = [None] + [Q(ff(k, j), ff(n, j)) for j in (1, 2, 3, 4)]
    w = Q(k * (n - k), n * (n - 1))
    g1 = w * Q(n - 2 * k, n - 2)**2                     # E g_1^2 = g1 (s_4 - A^2/n)
    return p[1] - 7 * p[2] + 12 * p[3] - 6 * p[4] - g1, 3 * (p[2] - 2 * p[3] + p[4]) - w * w + g1 / n


def right(n, k):
    w = Q(k * (n - k), n * (n - 1))
    c4 = -Q(2 * k * (k - 1) * (n - k) * (n - k - 1), (n - 1) * (n - 2)**2 * (n - 3))
    b = 2 * (1 - Q(n - 1, k * (n - k))) * (1 + Q(4 * n * n - 13 * n + 12, (n - 3) * (n - 2)**2))
    return c4, b * w * w


for n in range(41, 61):
    for k in range(1, 21):
        assert left(n, k) == right(n, k)
print("E g_2^2 = c_4 s_4 + c_2 A^2: identity in n and k")

random.seed(7)
for n, k in [(8, 2), (16, 2), (7, 3), (9, 3), (10, 4), (11, 3)]:    # the same, directly from the definition
    a = [Q(random.randint(-9, 9)) for _ in range(n)]
    s = sum(a) / n
    a = [x - s for x in a]
    A, s4 = sum(x**2 for x in a), sum(x**4 for x in a)
    S = list(combinations(range(n), k))
    f1 = [sum(a[i] for i in x) for x in S]
    W1 = sum(x * x for x in f1) / len(S)
    assert W1 == Q(k * (n - k), n * (n - 1)) * A
    b = []
    for i in range(n):
        through = [f1[r] for r, x in enumerate(S) if i in x]
        assert sum(through) / len(through) == a[i] * Q(n - k, n - 1)
        b.append(Q(n - 1, n - k) * (sum(x * x for x in through) / len(through) - W1))
        assert b[i] == Q(n - 2 * k, n - 2) * (a[i]**2 - A / n)
    assert sum(b) == 0
    g2 = [f1[r]**2 - W1 - sum(b[i] for i in x) for r, x in enumerate(S)]
    c4, c2 = right(n, k)
    assert sum(x * x for x in g2) / len(S) == c4 * s4 + c2 * A * A
print("the same by listing all k-sets, for six pairs (n, k)")

# 2. 64(n-1)(n-3)(n-2)^2 - 7n^2(4n^2-13n+12) = 36t^4 + 1883t^3 + 36476t^2 + 309120t + 962304, n = 16+t
for t in range(6):
    n = 16 + t
    assert 64 * (n - 1) * (n - 3) * (n - 2)**2 - 7 * n * n * (4 * n * n - 13 * n + 12) \
        == 36 * t**4 + 1883 * t**3 + 36476 * t**2 + 309120 * t + 962304
print("polynomial for n = 16 + t: identity")


# 3. The numbers at n = 8k
def up(x):                                              # rational upper bound of the square root
    D = 10**12
    return Q(isqrt(x.numerator * D * D // x.denominator) + 1, D)


p, l = Q(1, 8), Q(1, 7)
delta = p + l + l * l
eta = delta * (1 + up(Q(1, 2)))
assert delta < Q(2883, 10000) and eta < Q(4922, 10000) and 2 * (1 - p)**2 - 1 == Q(17, 32)
assert Q(6, 7)**7 < Q(3, 8) < Q(6, 7)**6
last = Q(6, 7) * (Q(1, 2) * Q(36, 49)**6 * 8**3 - Q(1, 8))
assert last > 34
print("n = 8k: delta = %.4f, eta < %.4f < 17/32, last step %.1f > 1" % (delta, eta, last))

# 4. Remark: the same proof for 7.4 k <= n < 8k and k >= 5, with the factor theta kept.
#    x = n/k runs through small cells [x0, x1]. p, lambda, delta are largest at x0. theta = (1-lambda)(n-1)/(n-2)
#    is at most its value at x1 with (n-1)/(n-2) <= 36/35, because n >= 37.
worst, cells, top = None, 120, None
for i in range(cells):
    x0, x1 = Q(74, 10) + Q(6, 10) * Q(i, cells), Q(74, 10) + Q(6, 10) * Q(i + 1, cells)
    p, l = 1 / x0, 1 / (x0 - 1)
    delta = p + l + l * l
    theta = min(Q(1), (1 - 1 / (x1 - 1)) * Q(36, 35))
    t = 1 / theta
    # d = mu + t (1 - delta - mu - sqrt(2 mu (delta - mu))), and the bracket is positive, so a smaller t is worse
    assert 1 - delta - delta / 2 * (1 + up(Q(3))) > 0
    # eta <= t delta - (t-1) + (delta/2)(t - 1 + sqrt((t-1)^2 + 2t^2)), the maximum over mu
    eta = t * delta - (t - 1) + delta / 2 * (t - 1 + up((t - 1)**2 + 2 * t * t))
    slack = 2 * (1 - p)**2 - 1 - eta
    worst = slack if worst is None else min(worst, slack)
    assert slack > 0
    # E g_2^2 <= 2 W_1^2: (n-1)/(k(n-k)) >= (4n^2-13n+12)/((n-3)(n-2)^2). The left side is at least (n-1)/(n^2 p(1-p)),
    # and the quotient of the sides is (n-1)(n-3)(n-2)^2 / (p(1-p) n^2 (4n^2-13n+12)). For n >= 37 it is at least
    # (36 * 34 * 35^2 / 37^4) / (4 p (1-p)), as 4n^2-13n+12 <= 4n^2 and the first factor increases.
    assert Q(36 * 34 * 35**2, 37**4) / (4 * p * (1 - p)) > 1
    # last step: rho = 1 - lambda, |F'| < 3p alpha, rho^5 > 3p, so u >= 5 and k >= 6
    rho = 1 - l
    assert rho**5 > 3 * p
    v = Q(5, 6) * (Q(1, 2) * rho**10 * p**-2 - p)
    assert v > 1 and rho**2 / p > 1
    top = v if top is None else min(top, v)
print("remark, 7.4k <= n < 8k and k >= 5: slack for eta at least %.4f, last step at least %.2f > 1" % (worst, top))

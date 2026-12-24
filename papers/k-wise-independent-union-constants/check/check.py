"""Checks for the paper on the constants c_k. Standard library only, one process, under a minute.
Exact rational arithmetic, and interval arithmetic with rigorous rounding where e^(-S) occurs. Section 4 proves the ten decimals of the
table in the paper. Everything else tests a statement that the paper proves by hand."""
import math
import os
import random
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from interval import I  # noqa: E402
from kwise import at, best, mean_poly, test_poly, weights  # noqa: E402


def iv(q):
    q = F(q)
    return I(q.numerator) / q.denominator


def exp(q):
    return iv(q).exp()


def say(*a):
    print(*a, flush=True)


def caught(name, wrong):
    """A planted error: the test must fail."""
    if wrong:
        sys.exit("planted error not found: " + name)
    say("   planted error found:", name)


C2 = 2 / (3 * (1 - exp(-2)))
C4 = 4 / (5 * (1 - exp(-2)))


# ---------------------------------------------------------------- 1. examples
def falling(z, j):
    v = 1
    for i in range(j):
        v *= z - i
    return v


def example(n):
    """The 5-wise independent law of the paper: probability that j events happen, for p = 2/(n-2)."""
    N = F(n - 2)
    return {0: (n - 4) * ((n - 4) ** 2 * N + 4) / (5 * N ** 4),
            1: 2 * n * (n - 4) * (n - 6) / (3 * N ** 4),
            2: 2 * n * (n - 1) * (n - 4) * (n * n - 6 * n + 12) / (3 * N ** 5),
            4: 4 * n * (n - 1) * (n - 3) / (3 * N ** 4),
            5: 2 * n * (n - 1) * (n - 3) * (n - 4) * (n - 6) / (15 * (n - 5) * N ** 4),
            n: 16 * (n - 4) / ((n - 5) * N ** 5)}


def moments_ok(law, n, p, k):
    return all(w >= 0 for w in law.values()) and all(
        sum(w * falling(z, j) for z, w in law.items()) == falling(n, j) * p ** j for j in range(k + 1))


def atoms_ok(law, n, p, k):
    """The definition: all events in a set of size at most k happen with probability p^size. Sums over all 2^n outcomes."""
    out = [(x, law.get(sum(x), F(0)) / comb(n, sum(x))) for x in product((0, 1), repeat=n)]
    return all(sum(w for x, w in out if all(x[i] for i in s)) == p ** j for j in range(k + 1) for s in combinations(range(n), j))


say("1. Examples (exact)")
coins = {0: F(1, 16), 2: F(10, 16), 4: F(5, 16)}
assert atoms_ok(coins, 5, F(1, 2), 4) and not atoms_ok(coins, 5, F(1, 2), 5)
assert (1 - coins[0]) / (1 - F(1, 2) ** 5) == F(30, 31)
say("   five coins with even parity: 4-wise and not 5-wise independent, ratio 30/31")
for n in range(6, 10):
    assert atoms_ok(example(n), n, F(2, n - 2), 5)
    assert n == 6 or not atoms_ok(example(n), n, F(2, n - 2), 6)
# After multiplication by 15 (n-5)(n-2)^5 each moment identity is a polynomial identity in n of degree at most 11. So 45 values prove it.
assert all(moments_ok(example(n), n, F(2, n - 2), 5) for n in range(6, 51))
row = []
for n in (6, 10, 20, 50, 100, 1000, 10000):
    r = (1 - example(n)[0]) / (1 - (1 - F(2, n - 2)) ** n)
    assert iv(r) > C4
    row.append(f"n={n}: {float(r):.5f}")
say("   the 5-wise independent law, all outcomes for n = 6..9, moments for n = 6..50; ratios", ", ".join(row))
limit = {0: F(1, 5), 2: F(2, 3), 5: F(2, 15)}
assert [sum(w * falling(z, j) for z, w in limit.items()) for j in range(6)] == [1, 2, 4, 8, 16, 16]
bad = dict(example(8))
bad[5] += F(1, 10 ** 9)
bad[4] -= F(1, 10 ** 9)
caught("one weight changed by 1e-9", moments_ok(bad, 8, F(1, 3), 5))

# ---------------------------------------------------------------- 2. linear programmes
def largest_none(p, k):
    """The largest probability that no event happens, for k-wise independent events with probabilities p. Exact simplex method.
    law(x) = product law(x) + sum over |U| > k of t_U f_U(x), f_U(x) = (-1)^|x| if x is contained in U, else 0. Start at t = 0."""
    n = len(p)
    big = [sum(1 << i for i in s) for j in range(k + 1, n + 1) for s in combinations(range(n), j)]
    rows = []
    for x in range(1 << n):
        w = F(1)
        for i in range(n):
            w *= p[i] if x >> i & 1 else 1 - p[i]
        sign = -1 if bin(x).count("1") % 2 else 1
        col = [-sign if x & ~U == 0 else 0 for U in big]
        rows.append([F(a) for a in col] + [F(-a) for a in col] + [w])
    goal = [F(1)] * len(big) + [F(-1)] * len(big)
    start, value, basis, m = rows[0][-1], F(0), [-1 - x for x in range(1 << n)], 2 * len(big)
    names = list(range(m))                                       # condensed tableau with Bland's rule
    while True:
        enter = min((names[j], j) for j in range(m) if goal[j] > 0) if any(g > 0 for g in goal) else None
        if enter is None:
            return start + value
        j = enter[1]
        ratios = [(rows[i][-1] / rows[i][j], basis[i], i) for i in range(len(rows)) if rows[i][j] > 0]
        if not ratios:
            raise RuntimeError("unbounded")
        _, _, i = min(ratios)
        piv = rows[i][j]
        rows[i] = [a / piv for a in rows[i]]
        rows[i][j] = 1 / piv
        for h in range(len(rows)):
            f = rows[h][j]
            if h != i and f:
                rows[h] = [a - f * b for a, b in zip(rows[h], rows[i])]
                rows[h][j] = -f / piv
        f = goal[j]
        value += f * rows[i][-1]
        goal = [a - f * b for a, b in zip(goal, rows[i])]
        goal[j] = -f / piv
        names[j], basis[i] = basis[i], names[j]


say("2. Exact linear programmes over all 2^n outcomes, different probabilities p_i")
rnd, count, low = random.Random(4), 0, {}
assert largest_none([F(1, 2)] * 5, 4) == F(1, 16)
for n, k, cases in ((4, 2, 12), (4, 3, 12), (5, 2, 8), (5, 3, 12), (5, 4, 20), (6, 4, 12), (6, 5, 12)):
    for case in range(cases):
        p = [F(rnd.randrange(0, 19), 20) for _ in range(n)] if case else [F(2, n - 1)] * n
        if not any(p):
            continue
        none, free = largest_none(p, k), math.prod(1 - a for a in p)
        T = -iv(free).ln()
        S = F(int(float(T.a) * 10 ** 9) - 1, 10 ** 9)                # a rational number slightly below T
        assert iv(S) < T
        assert none <= best(k - k % 2, S)[1][0], (p, k)               # Theorem 1(a), as A_k decreases and A_(2m+1) = A_(2m)
        ratio = (1 - none) / (1 - free)
        assert iv(ratio) > (C2 if k < 4 else C4)
        low[k] = min(low.get(k, 1), ratio)
        count += 1
say(f"   {count} cases, n = 4, 5, 6 and k = 2, ..., 5: Theorem 1(a) and the constants hold. Smallest ratios:",
    ", ".join(f"k={k}: {float(low[k]):.4f}" for k in sorted(low)))
three = (1 - largest_none([F(2, 5)] * 7, 3)) / (1 - F(3, 5) ** 7)
caught(f"the constant of k = 4 for seven events that are only 3-wise independent (ratio {float(three):.4f})", iv(three) > C4)


# ---------------------------------------------------------------- 3. the numbers in the proof of Theorem 2
def positive(f, a, b, depth=0):
    """f > 0 on [a, b] by interval arithmetic and bisection."""
    if f(iv(a) if a == b else I(iv(a).a, iv(b).b)) > 0:
        return True
    if depth > 14:
        return False
    m = (a + b) / 2
    return positive(f, a, m, depth + 1) and positive(f, m, b, depth + 1)


def horner(poly, x):
    v = I(0)
    for a in reversed(poly):
        v = v * x + a
    return v


say("3. Theorem 2: polynomials and inequalities (exact or with rigorous rounding)")
assert test_poly([1, 2, 4, 5]) == [1, -1, F(1, 2), -F(3, 20), F(1, 40)]
assert test_poly([2, 3, 5, 6]) == [1, -F(7, 9), F(5, 18), -F(1, 18), F(1, 180)]
for x in (F(1, 7), F(2, 7), F(3, 7), F(4, 7), F(5, 7)):                # polynomials of degree 4: five points are enough
    assert 1 - at(test_poly([1, 2, 4, 5]), 2 - x) - F(4, 5) == -x ** 2 / 5 + x ** 3 / 20 - x ** 4 / 40
    assert 1 - at(test_poly([2, 3, 5, 6]), 2 + x) - F(4, 5) == 7 * x / 45 - 7 * x ** 2 / 90 + x ** 3 / 90 - x ** 4 / 180
for k in (4, 6, 8, 10):                                              # the limits of the formulas of Berend, Ernst, Kontorovich and Kumar
    for S in (F(1, 3), F(1), F(5, 4), F(7, 4), F(2)):
        value = sum((-S) ** j / factorial(j) for j in range(k + 1)) + (2 * S ** (k - 1) * (1 - S) / factorial(k + 1) if S > 1 else 0)
        assert value == best(k, S)[1][0]
for a in range(1, 6):
    for S in (F(1, 3), F(2), F(17, 5)):
        assert 1 - at(test_poly([a, a + 1]), S) == S * (2 * a - S) / (a * (a + 1))
for S in (F(1, 3), F(2), F(27, 10), F(17, 2)):                       # the square: mean 1/sigma, value 1 at 0
    for m in (1, 2, 3):
        sigma = sum(S ** j / factorial(j) for j in range(m + 1))
        charlier = lambda j, z: sum((-1) ** i * comb(j, i) * falling(z, i) / S ** i for i in range(j + 1))  # noqa: E731
        p = [sum(S ** j / factorial(j) * charlier(j, z) for j in range(m + 1)) / sigma for z in range(2 * m + 1)]
        assert p[0] == 1 and at(mean_poly([v * v for v in p]), S) == 1 / sigma
c, M = C4, C4 - F(4, 5).numerator / iv(5)
assert I("0.9252") < c and c < I("0.92522") and I("0.1252") < M and M < I("0.12522")
assert positive(lambda x: c * 0 + I(5) / 8 - 2 * c / 3 - I("0.008"), F(0), F(0))
quad = [I("0.1252"), -I("0.1374"), I("0.0458")]
assert -(I(1) / 5 - M / 2) > -I("0.1374") and I(1) / 40 + M / 6 > I("0.0458")
assert positive(lambda v: horner(quad, v) - I("0.03"), F(0), F(1))
br = [I(7) / 45 - M, M / 2 - I(7) / 90, I(1) / 90 - M / 6, -I(1) / 180]
assert all(x > I(y) for x, y in zip(br, ("0.0303", "-0.0152", "-0.0098", "-0.0056")))
assert positive(lambda u: horner([I("0.0303"), -I("0.0152"), -I("0.0098"), -I("0.0056")], u) - I("0.012"), F(0), F(7, 10))
assert (1 - c) * I("3.7") - 2 * M > I("0.026") and (1 - c + c * exp(-F(27, 10))) * I("7.345") > I("1.005")
d = C2
assert d / I(1).exp() < I("0.29") and I(1) / 2 - d * (1 - exp(-1)) > I("0.012") and 1 - d - 2 * d * exp(-2) > I("0.02")


def gap(poly, const, a, b):
    """1 - mean(r) >= const (1 - e^(-S)) on [a, b], directly, without the estimates of the paper."""
    pol = [-x for x in poly]
    return positive(lambda S: horner([iv(x) for x in pol], S) + 1 - const * (1 - (-S).exp()), a, b)


e = F(1, 100)
assert gap(test_poly([1, 2, 4, 5]), c, e, 2 - e) and gap(test_poly([2, 3, 5, 6]), c, 2 + e, F(27, 10))
assert positive(lambda S: (1 - c + c * (-S).exp()) * (1 + S + S * S / 2) - 1, F(27, 10), F(30))
say(f"   c_2 = {C2}, c_4 = {C4}; all estimates of the proof hold, and the inequalities also hold directly")
caught("a constant that is larger by 0.2 per cent", gap(test_poly([1, 2, 4, 5]), c * I("1.002"), e, 2 - e))


# ---------------------------------------------------------------- 4. the table
def shift(poly, m):
    p = list(poly)
    for i in range(len(p)):
        for j in range(len(p) - 2, i - 1, -1):
            p[j] += m * p[j + 1]
    return p


def lower(k, digits, limit=400):
    """Proves 1 - A_k(S) >= c (1 - e^(-S)) for all S > 0, where c is the decimal number given. Small S: S^k/k! <= 1 - c is enough.
    Large S: 1/(1 + S + ... + S^m/m!) <= 1 - c is enough. In between: intervals, one test polynomial for each, Taylor at the centre."""
    c, m = F(digits), k // 2
    a = F(1)
    while (a + F(1, 8)) ** k / factorial(k) <= 1 - c:
        a += F(1, 8)
    assert a ** k / factorial(k) <= 1 - c
    b = a
    while sum(b ** j / factorial(j) for j in range(m + 1)) * (1 - c) < 1:
        b += F(1, 8)
    todo, steps = [(a, b, None)], 0
    while todo:
        x, y, W = todo.pop()
        steps += 1
        if steps > limit:
            return None
        mid, h = (x + y) / 2, (y - x) / 2
        W, _ = best(k, mid, W)
        assert W[0] >= 1 and len(set(W)) == k and all(v == u + 1 for u, v in zip(W[::2], W[1::2]))    # so r >= 0 and r(0) = 1
        q = [-v for v in test_poly(W)]
        q[0] += 1
        q = shift(q, mid)                                            # 1 - mean(r) as a polynomial in S - mid
        e = exp(-mid) * iv(c)                                        # c e^(-S) >= e (1 - (S - mid))
        slope = iv(q[1]) - e
        worst = iv(q[0] - c) + e - I(max(slope.a.copy_abs(), slope.b.copy_abs())) * iv(h) - iv(sum(abs(v) * h ** j for j, v in enumerate(q) if j > 1))
        if worst.a < 0:
            todo += [(mid, y, W), (x, mid, W)]
    return steps


TABLE = (("4", "0.9252141141", "2"), ("6", "0.9735080899", "3.117135035289"), ("8", "0.9899648256", "4.143770888497"),
         ("10", "0.9964380603", "5.238078631177"), ("12", "0.9987068357", "6.291643432355"), ("14", "0.9995181818", "7.255901148783"),
         ("16", "0.9998162498", "7.993319222080"), ("18", "0.9999317236", "9.072926661708"))
say("4. The table: c_k lies between the number shown and the number shown + 1e-10 (proved with rigorous rounding)")
golden = (1 + math.sqrt(5)) / 2
for k, digits, S in TABLE:
    k, S = int(k), F(S)
    W, w = best(k, S)
    assert min(w.values()) >= 0 and all(sum(x * falling(z, j) for z, x in w.items()) == S ** j for j in range(k + 1))
    above = (1 - iv(w[0])) / (1 - exp(-S))                           # an admissible law gives an upper bound for c_k
    assert above < iv(F(digits) + F(1, 10 ** 10))
    steps = lower(k, digits)
    assert steps
    say(f"   k = {k:2d}: {digits}  at S = {float(S):.6f}, S/k = {float(S) / k:.3f}, (1-c_k) phi^k = {(1 - float(digits)) * golden ** k:.3f},"
        f" {steps} intervals, pairs start at {W[::2]}")
assert exp(-2) > I("0.13533") and iv(F(9252141141, 10 ** 10)) < C4 and C4 < iv(F(9252141142, 10 ** 10))
assert I("0.7710117618") < C2 and C2 < I("0.7710117619")
caught("a value of c_6 that is larger by 2e-10", lower(6, "0.9735080901"))

# ---------------------------------------------------------------- 5. the golden ratio (floating point, tests only)
say("5. Theorem 4 (floating point tests)")


def ell(s):
    return -s - math.acosh(1 / (2 * s)) + math.sqrt(1 - 4 * s * s)


s0 = 1 / math.sqrt(5)
assert abs(ell(s0) + math.log(golden)) < 1e-14 and all(ell(i / 1000) < ell(s0) for i in range(1, 501) if i != 447)


def cumulative(y, s):
    """nu([0, y])"""
    if y <= 1 - 2 * s:
        return y
    if y >= 1 + 2 * s:
        return 1.0
    w = math.acos((y - 1) / (2 * s))
    return 1 - 2 * s / math.pi * (math.sin(w) - w * math.cos(w))


def G(x, s, n=20000):
    """The function of the paper: midpoint rule for the potential of the arcsine law."""
    total = 0.0
    for i in range(n):
        y = 1 + 2 * s * math.cos(math.pi * (i + 0.5) / n)
        total += x * math.log(x) - ((x - y) * math.log(abs(x - y)) if x != y else 0) - (y * math.log(y) if y > 0 else 0)
    return x * math.log(s / x) + x - s + total / n


for s in (0.25, s0, 0.5):
    band = [G(x, s) for x in (1.02 - 2 * s, 1 - s, 1, 1 + s, 0.99 + 2 * s)]
    assert max(abs(g - ell(s)) for g in band) < 1e-5 and G(1.2 + 2 * s, s) < ell(s) - 1e-3
    assert s == 0.5 or G((1 - 2 * s) / 2, s) > ell(s) + 1e-3
say("   the function G is constant on the band, with the value l(s), and l(1/sqrt 5) = -ln phi")
rows = []
for k in (10, 20, 40, 80, 160, 320):
    s, S = s0, k * s0
    starts = []
    for i in range(1, k // 2 + 1):
        lo, hi = 0.0, k * (1 + 2 * s)
        for _ in range(80):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if k * cumulative(mid / k, s) < 2 * i - 1 else (lo, mid)
        starts.append(math.floor(hi + 1e-9))
    assert starts[0] >= 1 and all(b - a >= 2 for a, b in zip(starts, starts[1:]))
    W = [y for a in starts for y in (a, a + 1)]
    for t in range(4 * k):
        y = t * (2 * k + 2) / (4 * k)
        assert abs(sum(x <= y for x in W) - k * cumulative(y / k, s)) <= 2 + 1e-6
    assert all(z in W for z in range(1, math.floor(k * (1 - 2 * s)) + 1))
    logw = lambda z: -S + z * math.log(S) - math.lgamma(z + 1)       # noqa: E731
    up = sum(math.exp(logw(z) + sum(math.log(abs(z - x) / x) for x in W)) for z in range(1, 8 * k) if z not in W)
    X = W + [W[-1] + 1]
    down = min(math.exp(logw(x) - sum(math.log(y / abs(y - x)) for y in X if y != x)) for x in X)
    assert down < up
    if k <= 20:
        excess = float(best(k, F(round(S * 1000), 1000))[1][0]) - math.exp(-round(S * 1000) / 1000)
        assert down < excess * 1.01 and excess < up * 1.01
    rows.append(f"k={k}: {math.log(down) / k:.4f}, {math.log(up) / k:.4f}")
say("   (1/k) ln of the lower and upper bound for A_k(S) - e^(-S) at S = k/sqrt 5; the limit is", f"{-math.log(golden):.4f}")
say("  ", "; ".join(rows))


def chen(p, delta, n=20000):
    """The rate I_p(delta) of S. Chen, formula (1.10)."""
    kap = 2 * p - 1
    A, B = (1 / kap + kap) / 2, (1 / kap - kap) / 2
    h = (kap - delta) / n
    return h * sum(math.acosh(max(1.0, (1 / (delta + (i + 0.5) * h) - A) / B)) for i in range(n))


for s in (0.25, s0, 0.45):
    al = 1e-4
    assert abs((math.log(1 - s * al) - chen(1 - s * al, 1 - al)) / al - ell(s)) < 2e-3
say("   l(s) agrees with the limit p -> 1 of the rate of S. Chen")
caught("l(s) with the wrong sign of the square root", abs(-s0 - math.acosh(1 / (2 * s0)) - math.sqrt(1 - 4 * s0 * s0) + math.log(golden)) < 1e-3)
say("ALL TESTS PASS")

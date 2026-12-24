"""Checks for the page. Standard Python only, a few seconds.
Parts 1 to 4 decide with exact fractions whether all roots of a polynomial lie inside the unit circle
(Schur and Cohn). In part 2 the exact answers are compared with the angles, which are floating point
numbers. Part 5 is a simulation. Parts 2 and 5 are tests, not a proof.
In every part planted errors have to be caught."""
from fractions import Fraction as F
from math import acos, sqrt


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def all_inside(c):
    """Are all roots of c (leading coefficient first) inside the unit circle? Exact."""
    a = [F(x) for x in c]
    while len(a) > 1:
        if abs(a[-1]) >= abs(a[0]):
            return False
        m = len(a) - 1
        a = [a[0] * a[i] - a[-1] * a[m - i] for i in range(m)]
        a = [x / a[0] for x in a]
    return True


assert all_inside([4, 0, -1]) and not all_inside([1, 0, -4]) and not all_inside([1, 0, 1])


def characteristic(m, b):
    """z^(m+1) + 2 b z^m - b"""
    return [F(1), 2 * b] + [F(0)] * (m - 1) + [-b]


def from_L(L):
    """L rational: p = L(L-1) and b = p/L^2 = (L-1)/L"""
    return L * (L - 1), (L - 1) / L


# 1. odd delays: the 2-cycle, with p = (3 + r^2)/4 and r rational, so that u and v are rational
def charpoly(A):
    n, M, c = len(A), None, [F(1)]
    for k in range(1, n + 1):
        M = [[F(i == j) for j in range(n)] for i in range(n)] if M is None else \
            [[x + (c[-1] if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(M)]
        M = [[sum(A[i][k] * M[k][j] for k in range(n) if A[i][k]) for j in range(n)] for i in range(n)]
        c.append(-sum(M[i][i] for i in range(n)) / k)
    return c


def step(p, now, old, m):
    """derivative of (x_n, ..., x_(n-m)) -> (x_(n+1), ..., x_(n-m+1))"""
    J = [[F(0)] * (m + 1) for _ in range(m + 1)]
    J[0][0] = -2 * p * old / now ** 3
    J[0][m] += p / now ** 2
    for i in range(m):
        J[i + 1][i] = F(1)
    return J


def cycle(r, m, factor=1):
    p = (3 + r * r) / 4
    u, v = p * (1 + r) / (2 * (1 - p)), p * (1 - r) / (2 * (1 - p))
    x = [u if n % 2 == 0 else v for n in range(3 * m + 6)]
    assert all(x[n + 1] == 1 + p * x[n - m] / x[n] ** 2 for n in range(m, 3 * m + 5))
    h = (m + 1) // 2
    c1, c2, aa = p / v ** 2, p / u ** 2, factor * 4 * p * p / (u * v) ** 2
    # (y^h - c1)(y^h - c2) - aa y^(2h-1), the equation of the proof with y = 1/w
    q = [F(0)] * (2 * h + 1)
    q[0] += 1
    q[h] -= c1 + c2
    q[2 * h] += c1 * c2
    q[1] -= aa
    if m <= 7:
        A, B = step(p, v, u, m), step(p, u, v, m)
        two = [[sum(B[i][k] * A[k][j] for k in range(m + 1)) for j in range(m + 1)] for i in range(m + 1)]
        assert charpoly(two) == q
    assert all_inside(q)
    p0, L = p, (1 + sqrt(1 + 4 * p)) / 2
    assert not all_inside(characteristic(m, F((L - 1) / L)))
    return p0


count = 0
for m in range(1, 24, 2):
    for i in range(1, 20):
        cycle(F(i, 20), m)
        count += 1
must_fail(lambda: cycle(F(1, 2), 5, 2))
must_fail(lambda: cycle(F(1, 2), 4))
must_fail(lambda: cycle(F(1, 20), 9, F(101, 100)))
print("1. odd delays: 2-cycle attracts, equilibrium repels:", count, "cases")


# 2. even delays: the threshold phi/u
def ratio(b):
    b = float(b)
    return acos((5 * b * b - 1) / (4 * b * b)) / acos((1 + 3 * b * b) / (4 * b))


def threshold(rule):
    """exact test of the roots against the rule, L from 3/2 to the golden ratio"""
    n = 0
    for i in range(1, 47):
        L = F(3, 2) + F(i, 400)
        p, b = from_L(L)
        assert F(3, 4) < p < 1
        for m in range(2, 31, 2):
            assert abs(m - ratio(b)) > 1e-6
            assert all_inside(characteristic(m, b)) == rule(m, b)
            n += 1
    return n


print("2. even delays: all roots inside exactly for m < phi/u:", threshold(lambda m, b: m < ratio(b)), "cases")
must_fail(lambda: threshold(lambda m, b: m < ratio(b) + 0.5))
must_fail(lambda: threshold(lambda m, b: m < ratio(b) - 0.5))
must_fail(lambda: threshold(lambda m, b: m < 7))

# m = 2 and m = 4 up to p = 1, because phi/u falls
golden = (3 - sqrt(5)) / 2
bs = [1 / 3 + (golden - 1 / 3) * i / 2000 for i in range(1, 2001)]
assert all(ratio(a) > ratio(b) for a, b in zip(bs, bs[1:]))
assert abs(ratio(golden) - 5.945337918) < 1e-8
print(f"   phi/u falls to {ratio(golden):.4f} for p -> 1")


# 3. two exact examples
def example(m, L, z0, radius):
    p, b = from_L(L)
    assert F(3, 4) < p < 1 and L == 1 + p * L / L ** 2
    c = characteristic(m, b)
    assert not all_inside(c)

    def mul(x, y):
        return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]
    f, d = (F(0), F(0)), (F(0), F(0))
    for a in c:                                                         # value and derivative at z0
        d = mul(d, z0)
        d = d[0] + f[0], d[1] + f[1]
        f = mul(f, z0)
        f = f[0] + a, f[1]
    e = F(1, 10 ** 5)                       # a root lies within (m+1) |f/f'| of z0
    assert (m + 1) ** 2 * (f[0] ** 2 + f[1] ** 2) < e ** 2 * (d[0] ** 2 + d[1] ** 2)
    assert z0[0] ** 2 + z0[1] ** 2 > (F(radius) + e) ** 2
    return p


SIX = F(-9421013, 10 ** 7), F(3365131, 10 ** 7)
EIGHT = F(-9683087, 10 ** 7), F(2779859, 10 ** 7)
assert example(6, F(55, 34), SIX, "1.00038") == F(1155, 1156)
assert example(8, F(8, 5), EIGHT, "1.0074") == F(24, 25)
must_fail(lambda: example(6, F(8, 5), SIX, "1.00038"))
must_fail(lambda: example(6, F(55, 34), SIX, "1.0005"))
must_fail(lambda: example(8, F(8, 5), (EIGHT[0], EIGHT[1] + F(1, 1000)), "1.0074"))
print("3. exact examples: m = 6, p = 1155/1156 and m = 8, p = 24/25 have a root outside the unit circle")


# 4. the thresholds p_m, enclosed with exact tests on both sides
def enclose(m, digits=5):
    lo, hi = F(3, 2), F(1618, 1000)
    assert all_inside(characteristic(m, from_L(lo + F(1, 10 ** 6))[1]))
    assert not all_inside(characteristic(m, from_L(hi)[1]))
    while from_L(hi)[0] - from_L(lo)[0] > F(1, 10 ** (digits + 2)):
        mid = F(round((lo + hi) / 2 * 10 ** 12), 10 ** 12)
        if all_inside(characteristic(m, from_L(mid)[1])):
            lo = mid
        else:
            hi = mid
    return from_L(lo)[0], from_L(hi)[0]


TABLE = {6: "0.99597", 8: "0.89822", 10: "0.85025", 12: "0.82274", 14: "0.80537", 16: "0.79363", 20: "0.77919"}


def table(T):
    for m, s in T.items():
        lo, hi = enclose(m)
        assert abs(lo - F(s)) < F(6, 10 ** 6) and abs(hi - F(s)) < F(6, 10 ** 6)
    return True


assert table(TABLE)
must_fail(lambda: table({8: "0.89824"}))
print("4. unstable for p above p_m:", ", ".join(f"p_{m} = {s}" for m, s in TABLE.items()))


# 5. simulation for p = 0.96
def simulate(m, p=0.96, steps=20000):
    L = (1 + sqrt(1 + 4 * p)) / 2
    x = [L + 0.01 * (-1) ** i for i in range(m + 1)]
    for _ in range(steps):
        x.append(1 + p * x[-1 - m] / x[-1] ** 2)
    return min(x[-500:]), max(x[-500:])


print("5. p = 0.96, equilibrium 1.6, smallest and largest value after 20,000 steps:")
for m in (2, 4, 6, 8, 10):
    a, b = simulate(m)
    print(f"   m = {m:2d}: {a:.2f} to {b:.2f}")
    assert (b - a < 1e-6) == (m <= 6)
print("ALL TESTS PASS")

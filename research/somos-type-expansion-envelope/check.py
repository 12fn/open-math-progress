"""Checks for the page. Standard Python only, well under a minute.
Coefficients and partial sums are exact fractions. The value R_M(x) is enclosed between two
rational numbers (integers over 10^80, always rounded outwards), so the comparisons in parts 1, 3
and 4 are rigorous for the cases tested. These are tests of single cases, not a proof."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb

ONE = 10 ** 80                                                          # fixed point: v means v/ONE


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


def floor(q):
    return q.numerator * ONE // q.denominator


def ceil(q):
    return -(-q.numerator * ONE // q.denominator)


# the coefficients, recursion (1) of PROOF.md
def coeffs(z, M, J):
    a = {}
    for j in range(M, J + 1):
        s = sum((-1) ** (j - k) * comb(j - 1, j - k) * a[k] for k in range(M, j))
        a[j] = (F((-1) ** j, j) + z * s) / (1 - z)
    return a


def partial(a, M, J, x):
    return sum((a[j] / x ** j for j in range(M, J + 1)), F(0))


# rigorous bounds for R_M(x)
@lru_cache(None)
def log_bounds(y):
    """ln((y+1)/y) = 2 (u + u^3/3 + u^5/5 + ...) with u = 1/(2y+1)."""
    u = 1 / (2 * y + 1)
    p, q = u.numerator ** 2, u.denominator ** 2
    lo, hi, plo, phi, k = 0, 0, floor(2 * u), ceil(2 * u), 1
    while phi > 1:
        lo += plo // k
        hi += -(-phi // k)
        plo, phi, k = plo * p // q, -(-phi * p // q), k + 2
    return lo, hi + 1 + ceil(F(phi, ONE) / (1 - u * u))                 # the last part covers the tail


def phi_bounds(y, M):
    """Bounds for (-1)^M phi_M(y), which is positive."""
    head = 1 / y - sum((F((-1) ** j, j) / y ** j for j in range(2, M)), F(0))
    lo, hi = log_bounds(y)
    lo, hi = floor(head) - hi, ceil(head) - lo
    return (lo, hi) if M % 2 == 0 else (-hi, -lo)


@lru_cache(None)
def R_bounds(z, M, x):
    """R_M(x) = sum z^i phi_M(x+i). The tail is below z^i/(1-z) / (M (x+i)^M)."""
    lo = hi = i = 0
    zlo = zhi = ONE
    while zhi > 10 ** 14:                                               # until z^i < 10^-66
        a, b = phi_bounds(x + i, M)
        assert 0 < a <= b
        lo += zlo * a // ONE
        hi += -(-zhi * b // ONE)
        zlo = zlo * z.numerator // z.denominator
        zhi = -(-zhi * z.numerator // z.denominator)
        i += 1
    hi += ceil(F(zhi, ONE) / (1 - z) / (M * (x + i) ** M))
    lo, hi = F(lo, ONE), F(hi, ONE)
    assert hi - lo < F(1, 10 ** 60)
    return (lo, hi) if M % 2 == 0 else (-hi, -lo)


# 1. the example by hand: z = 1/2, M = 2, x = 2
def example(a3):
    a = coeffs(F(1, 2), 2, 3)
    assert a == {2: 1, 3: a3}
    assert partial(a, 2, 2, F(2)) == F(1, 4) and partial(a, 2, 3, F(2)) == F(-1, 12)
    lo, hi = R_bounds(F(1, 2), 2, F(2))
    return F(-1, 12) < 0 < lo < hi < F(1, 4)


assert example(F(-8, 3))
must_fail(lambda: example(F(8, 3)))
print("1. m = 2, x = 2: a_2 = 1, a_3 = -8/3, S_2 = 1/4, S_3 = -1/12, and the value is",
      f"{float(R_bounds(F(1, 2), 2, F(2))[0]):.6f}")


# 2. the coefficients against the printed ones
def ma_chen(m, J):
    """Recursion (2.3) of Ma and Chen."""
    a = {}
    for j in range(m, J + 1):
        s = sum((-1) ** k * a[k] * comb(j - 1, j - k) for k in range(m, j))
        a[j] = F((-1) ** j, m - 1) * (F(m, j) + s)
    return a


def xu(z, J):
    """Recursion (3.22), (3.23) of Xu."""
    c = {2: 1 / (2 * (1 - z))}
    for k in range(3, J + 1):
        s = sum((-1) ** (k - j) * comb(k - 1, j - 1) * c[j] for j in range(2, k))
        c[k] = z / (1 - z) * s + F((-1) ** k) / (k * (1 - z))
    return c


PRINTED = {2: [F(1), F(-8, 3), F(23, 2), F(-332, 5), F(479), F(-29024, 7)],
           3: [F(-1, 2), F(9, 8), F(-81, 20), F(37, 2), F(-5661, 56)],
           4: [F(1, 3), F(-32, 45), F(68, 27), F(-2080, 189), F(9017, 162)]}
for m in range(2, 9):
    assert ma_chen(m, m + 15) == coeffs(F(1, m), m, m + 15)


def printed(table):
    return all(list(coeffs(F(1, m), m, m + len(v) - 1).values()) == v for m, v in table.items())


assert printed(PRINTED)
must_fail(lambda: printed({**PRINTED, 4: PRINTED[4][:-1] + [F(9016, 162)]}))
ZS = [F(1, 20), F(1, 7), F(1, 3), F(1, 2), F(3, 4), F(9, 10)]
for z in ZS:
    c = coeffs(z, 2, 20)
    assert xu(z, 20) == c
    assert c[4] == (3 * z ** 2 + 8 * z + 1) / (4 * (1 - z) ** 3)
    assert c[5] == -(4 * z ** 3 + 33 * z ** 2 + 22 * z + 1) / (5 * (1 - z) ** 4)
print("2. the coefficients agree with the recursions and with the printed values in both papers")


# 3. the envelope
def envelope(z, M, x, a, J0, J1):
    """The two claims of the theorem for J = J0, ..., J1."""
    lo, hi = R_bounds(z, M, x)
    for J in range(J0, J1 + 1):
        s = partial(a, M, J, x)
        d = (lo - s, hi - s) if J % 2 else (s - hi, s - lo)
        assert (-1) ** (J + 1) * a[J + 1] > 0
        assert 0 < d[0] and d[1] < abs(a[J + 1]) / x ** (J + 1)
    return True


count = 0
for z in ZS:
    for M in (2, 3, 4, 7):
        a = coeffs(z, M, M + 25)
        for x in (F(1, 2), F(1), F(2), F(7, 3), F(5), F(20)):
            assert envelope(z, M, x, a, M - 1, M + 24)
            count += 26
print("3. sign and size of the error are right in all", count, "cases (rigorous enclosures)")
a = coeffs(F(1, 2), 2, 27)
assert envelope(F(1, 2), 2, F(1000), a, 1, 26)
must_fail(lambda: envelope(F(1, 2), 2, F(1000), {**a, 9: a[9] * F(51, 50)}, 1, 26))
must_fail(lambda: envelope(F(1, 2), 2, F(20), {j: abs(v) for j, v in a.items()}, 1, 26))
must_fail(lambda: envelope(F(1, 3), 2, F(20), a, 1, 26))
must_fail(lambda: envelope(F(1, 2), 3, F(20), a, 2, 26))


# 4. Conjecture 3.1 of Ma and Chen
def order(m, n, N):
    """Which order of the two sides of (3.12) is right? The common factor 1/m^n is left out."""
    a, x = coeffs(F(1, m), m, 2 * N + 1), F(n + 1)
    lo, hi = R_bounds(F(1, m), m, x)
    left, right = ((-1) ** m * partial(a, m, J, x) for J in (2 * N, 2 * N + 1))
    lo, hi = (lo, hi) if m % 2 == 0 else (-hi, -lo)
    if left < lo and hi < right:
        return "as printed"
    if right < lo and hi < left:
        return "exchanged"
    return "neither"


print("4. the two sides of (3.12), for n = 0 to 12 and six values of N:")
for m in range(2, 10):
    found = {order(m, n, N) for n in range(13) for N in range(m // 2, m // 2 + 6)}
    assert found == {"exchanged" if m % 2 == 0 else "as printed"}
    print(f"   m = {m}: right {found.pop()}")
must_fail(lambda: order(2, 1, 1) == "as printed")


# 5. the steps of the proof, exact
def rem(k, J, y):
    return 1 / (y + 1) ** k - sum(((-1) ** (j - k) * comb(j - 1, j - k) / y ** j
                                   for j in range(k, J + 1)), F(0))


def step(z, M, J, y, eps=0):
    a = coeffs(z, M, J)
    lhs = partial(a, M, J, y) - z * partial(a, M, J, y + 1)
    rhs = sum((F((-1) ** j, j) / y ** j for j in range(M, J + 1)), F(0))
    rhs -= z * sum((a[k] * rem(k, J, y) for k in range(M, J + 1)), F(0))
    assert all((-1) ** (J + 1 - k) * rem(k, J, y) > 0 for k in range(M, J + 1))
    return lhs == rhs + eps


for z in ZS:
    for M in (2, 3, 5):
        for J in range(M - 1, M + 8):
            assert all(step(z, M, J, y) for y in (F(1, 3), F(1), F(9, 2)))
must_fail(lambda: step(F(1, 2), 2, 6, F(1), F(1, 10 ** 30)))


# 6. the closed form for the coefficients, and formula (2) with floating point numbers
def closed(z, M, j, terms):
    """C(j-1, M-1) sum_i z^i int_0^1 (1-u)^(M-1) (i+u)^(j-M) du, cut off."""
    l, s = j - M, F(0)
    for i in range(terms):
        s += z ** i * sum(comb(l, r) * i ** (l - r) * F(1, M * comb(M + r, r)) for r in range(l + 1))
    return comb(j - 1, M - 1) * s


def closed_ok(shift):
    for z in (F(1, 7), F(1, 3), F(1, 2)):
        for M in (2, 3, 5):
            a = coeffs(z, M, M + 6)
            for j in a:
                assert 0 < abs(a[j]) - closed(z, M, j + shift, 200) < F(1, 10 ** 40)
    return True


assert closed_ok(0)
must_fail(lambda: closed_ok(1))


def simpson(z, M, x, n=200):
    t = 0.0
    for i in range(120):
        for r in range(n + 1):
            u = r / n
            t += z ** i * (1 if r in (0, n) else 4 if r % 2 else 2) / 3 / n * (1 - u) ** (M - 1) / (x + i + u) ** M
    return t


for z, M, x in ((F(1, 2), 2, 2), (F(1, 3), 3, 2), (F(3, 4), 4, 3)):
    assert abs(simpson(float(z), M, x) - (-1) ** M * float(R_bounds(z, M, F(x))[0])) < 1e-9
print("5. the steps of the proof are right (exact), 6. so are the closed form (40 digits)")
print("   and the integral (9 digits, floating point)")
print("ALL TESTS PASS")

"""Checks for the page. Standard Python only, well under a minute.
Part 1 is exact (fractions). The other parts use many decimal digits. These are tests, not a proof.

F(nu, z) = sum over k of (-1)^k c_k with c_k = (z^2/4)^k / (k! (nu+1)(nu+2)...(nu+k)).
F is J_nu(z) times a positive factor, for nu > 0 and z > 0. So both have the same zeros and signs."""
import math
from bisect import bisect
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


# 1. the counterexample with L = 2, exact
def bounds(a, b, z, terms=60):
    """Lower and upper bound of F(nu, z) for all nu in [a, b]. Each c_k falls when nu grows.
    The tail of an alternating series with falling terms is smaller than its first term."""
    a, b, z = Q(a), Q(b), Q(z)
    y = z * z / 4
    big = small = lo = hi = Q(1)
    for k in range(1, terms):
        big, small = big * y / (k * (a + k)), small * y / (k * (b + k))
        lo, hi = (lo - big, hi - small) if k % 2 else (lo + small, hi + big)
    assert y / (terms * (a + terms)) < 1
    tail = big * y / (terms * (a + terms))
    return lo - tail, hi + tail


def sign(a, b, z):
    lo, hi = bounds(a, b, z)
    assert lo > 0 or hi < 0, "sign not decided"
    return 1 if lo > 0 else -1


A, B = "3.2383692821", "3.2383692822"
TA, TB = "6.67091542604", "6.67091542613"


def example(a, b, ta, tb):
    two = lambda t: 2 * Q(t)
    # for all nu in [a, b]: a zero theta in (6, 7) and a zero eta in (12.5, 14)
    assert [sign(a, b, z) for z in ("6", "7", "12.5", "14")] == [1, -1, 1, -1]
    # nu = a: theta < ta and 2 ta < eta.   nu = b: theta > tb and 2 tb > eta
    return [sign(a, a, ta), sign(a, a, two(ta)), sign(b, b, tb), sign(b, b, two(tb))] == [-1, 1, 1, -1]


assert example(A, B, TA, TB)
must_fail(lambda: example(A, A, TA, TB))                    # no change of sign without a change of nu
must_fail(lambda: example("3.2383692822", "3.2383692823", TA, TB))
must_fail(lambda: example("3.2383692820", "3.2383692821", TA, TB))
print(f"1. exact signs of J_nu(z): for one order nu between {A} and {B}")
print("   there is a zero theta such that 2 theta is a zero, too")
for nu, z in ((A, TA), (A, 2 * Q(TA)), (B, TB), (B, 2 * Q(TB))):
    lo, hi = bounds(nu, nu, z)
    assert (hi - lo) < abs(lo) / 10 ** 6
    print(f"   F({nu}, {float(Q(z)):.11f}) = {float(lo):+.3e}")
for z in ("6", "7", "12.5", "14"):
    lo, hi = bounds(A, B, z)
    assert hi - lo < Q(1, 10 ** 6)
    print(f"   F(nu, {z}) = {float(lo):+.5f} for all these nu")


# 2. zeros with many digits
def value(nu, z):
    y, t, s, k = z * z / 4, D(1), D(1), 0
    while True:
        k += 1
        t = -t * y / (k * (nu + k))
        s += t
        if k > z and abs(t) < D(10) ** -30:
            return s


def zero(nu, k, cache={}):
    """The k-th positive zero for nu >= 1/2. Zeros are at least pi apart, and the first is above nu.
    So a step of 1 meets at most one zero."""
    key = nu, k
    if key not in cache:
        with localcontext() as c:
            c.prec = 40 + int(1.6 * k + float(nu))
            nu = D(nu)
            z, left, s = nu, k, 1
            while left:
                z += 1
                t = 1 if value(nu, z) > 0 else -1
                left -= s != t
                s = t
            a, b = z - 1, z
            for _ in range(60):
                m = (a + b) / 2
                a, b = (a, m) if (value(nu, m) > 0) == (s > 0) else (m, b)
            cache[key] = a
    return cache[key]


def g(nu, L, n, q):
    return zero(nu, q) - L * zero(nu, n)


def bad_order(L, n, q, a, b, steps=44):
    """An order between a and b where L times the n-th zero is the q-th zero."""
    a, b = D(a), D(b)
    assert g(a, L, n, q) > 0 > g(b, L, n, q)
    for _ in range(steps):
        m = (a + b) / 2
        a, b = (m, b) if g(m, L, n, q) > 0 else (a, m)
    return a


H = D("1.5")
for k in range(1, 13):
    assert k * math.pi < zero(H, k) < (k + .5) * math.pi    # the roots of tan x = x
    assert abs(math.tan(zero(H, k)) - float(zero(H, k))) < 1e-9
    assert abs(float(zero(D("0.5"), k)) - k * math.pi) < 1e-12
print("2. for each L an order nu above 3/2 and its first zero theta with J_nu(theta) = J_nu(L theta) = 0:")
print("   L, number of the zero L theta, nu, theta")
for L in range(2, 8):
    q = -(-3 * L // 2)
    nu = bad_order(L, 1, q, H, 30)
    assert g(H, L, 1, q) > 0
    print(f"   {L}   {q:2d}   {nu:.8f}   {zero(nu, 1):.8f}")
must_fail(lambda: bad_order(2, 1, 2, H, 30))                 # the second zero is too near
for q in (2, 3, 5):                                         # step 2 of the proof
    nu = D(math.ceil(2 * math.sqrt(2) * math.pi * q))
    assert nu < zero(nu, 1) and zero(nu, q) < 2 * nu
print("   and for nu = 2 sqrt(2) pi q the q-th zero is below 2 nu (tested for q = 2, 3, 5)")

# 3. density
print("3. L theta is the zero number L n + m, theta the zero number n. The order tends to 1/2 + 2m/(L-1):")
for L, m, ns in ((2, 1, (1, 3, 10, 30)), (3, 1, (1, 3, 10, 20)), (4, 1, (1, 3, 10))):
    lim = D("0.5") + D(2 * m) / (L - 1)
    row = [bad_order(L, n, L * n + m, "0.6", 12, 24) for n in ns]
    dist = [abs(r - lim) for r in row]
    assert all(a > b for a, b in zip(dist, dist[1:]))
    assert D("0.6") < dist[-1] * ns[-1] / (dist[-2] * ns[-2]) < D("1.4")  # the distance is like 1/n
    print(f"   L = {L}, m = {m}, limit {lim:.5f}:", ", ".join(f"n = {n}: {r:.5f}" for n, r in zip(ns, row)))

# 4. integer orders, evidence only
near, cases = [], 0
for nu in range(1, 9):
    zs = [zero(D(nu), k) for k in range(1, 31)]
    for n, t in enumerate(zs, 1):
        for L in range(2, 31):
            x = L * t
            if x > zs[-1]:
                break
            i = bisect(zs, x)
            cases += 1
            near.append((min(abs(x - y) for y in zs[max(0, i - 1):i + 1]), nu, L, n))
d, nu, L, n = min(near)
assert d > D("0.001")
print(f"4. orders 1 to 8, the first 30 zeros: {cases} multiples, none is a zero.")
print(f"   The smallest distance to a zero is {d:.5f} (nu = {nu}, L = {L}, zero number {n}). This proves nothing.")
print("ALL TESTS PASS")

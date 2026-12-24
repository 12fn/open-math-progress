"""Proof in exact rational arithmetic that K = 102329 users can do better than time division with silent idle users.
All numbers are intervals of fractions with denominator 2^240, rounded outward. Only integers of Python are used."""
from fractions import Fraction as F
import sys

BITS = 240


class V:
    """interval [a,b] * 2^-BITS with integers a <= b"""
    def __init__(self, a, b):
        self.a, self.b = a, b

    @staticmethod
    def of(x):
        n = x.numerator << BITS
        return V(n // x.denominator, -(-n // x.denominator))

    def __add__(self, o):
        return V(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return V(-self.b, -self.a)

    def __sub__(self, o):
        return self + -o

    def __mul__(self, o):
        p = [x * y for x in (self.a, self.b) for y in (o.a, o.b)]
        return V(min(p) >> BITS, -(-max(p) >> BITS))

    def __truediv__(self, o):
        assert o.a > 0
        return self * V((1 << 2 * BITS) // o.b, -(-(1 << 2 * BITS) // o.a))


ONE = V.of(F(1))
HALF = V.of(F(1, 2))


def ball(x):
    """[-|x|, |x|]"""
    m = max(abs(x.a), abs(x.b))
    return V(-m, m)


def log(x):
    """ln x for x > 0: 2 artanh(z), z = (x-1)/(x+1), |z| < 0.98; the tail is below 2|z|^n/(1-z^2) <= 60 |z|^n"""
    z = (x - ONE) / (x + ONE)
    assert max(abs(z.a), abs(z.b)) * 100 < 98 << BITS
    zz, p, s, n = z * z, z, V(0, 0), 1
    while max(abs(p.a), abs(p.b)) > 1000:
        s = s + p / V.of(F(n))
        p, n = p * zz, n + 2
    t = ball(p)
    return s + s + V(60 * t.a, 60 * t.b)


def root(x):
    from math import isqrt
    return V(isqrt(x.a << BITS), isqrt(x.b << BITS) + 1)


def arctan_inverse(n):
    s = V(0, 0)
    for j in range(200):
        s = s + V.of(F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)))
    e = V.of(F(1, n ** 400))
    return s + ball(e)


PI = V.of(F(16)) * arctan_inverse(5) - V.of(F(4)) * arctan_inverse(239)
ROOT = root(PI + PI)


def psi(x):
    """Phi(x) - 1/2 for 0 <= x < 2: alternating series; the terms decrease from n = 2 on, so the tail is below the last term"""
    assert 0 <= x.a and x.b < 2 << BITS
    t, s, n = x, x, 0
    while n < 3 or max(abs(t.a), abs(t.b)) > 1000:
        n += 1
        t = -(t * x * x / V.of(F(2 * n)))
        s = s + t / V.of(F(2 * n + 1))
    return (s + ball(t)) / ROOT


def h(q):
    return -(q * log(q)) - (ONE - q) * log(ONE - q)


TAU, B, E = F(17833888, 10**7), F(4620263, 10**7), F(213584719, 10**11)     # mass 1-E at -TAU, mass E at B


def difference(K):
    """I(S;Y) - g(Var S + m^2/K) in nats, with the power and I"""
    m, var = -TAU * (1 - E) + B * E, E * (1 - E) * (B + TAU) ** 2
    P = var + m * m / K
    q0, q1 = HALF - psi(V.of(TAU)), HALF + psi(V.of(B))
    e, f = V.of(E), V.of(1 - E)
    I = h(f * q0 + e * q1) - f * h(q0) - e * h(q1)
    g = log(V.of(F(2))) - h(HALF + psi(root(V.of(P))))
    return P, I, I - g


def show(x, digits):
    return f"{F(x.a + x.b, 2 << BITS).__float__():.{digits}e}"


if __name__ == "__main__":
    for K in (102328, 102329):
        P, I, d = difference(K)
        bits = d / log(V.of(F(2)))
        assert (d.b - d.a) < 1 << (BITS - 160)                                # width below 2^-160
        print(f"K={K}: total power {float(P):.12f}, I = {show(I, 12)} nats, I - g = {show(d, 6)} nats = {show(bits, 6)} bits")
    print("PROVED: K = 102329 users do better than time division with silent idle users at this power" if d.a > 0 else "FAIL")
    sys.exit(0 if d.a > 0 else 1)

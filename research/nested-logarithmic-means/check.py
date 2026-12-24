"""Checks for the page. Standard Python only, a few seconds.
Part 1 is exact: the identities and derivatives in the proof are identities between polynomials in
w, c = cosh x, s = sinh x, d = cosh wx, q = sinh wx, with s^2 = c^2 - 1 and q^2 = d^2 - 1.
Parts 2 to 5 compare numbers that are computed with 80 digits. They test single cases, they are
not a proof. In every part planted errors have to be caught."""
from decimal import Decimal as Dec, getcontext

getcontext().prec = 80


def must_fail(test):
    """A planted error has to be caught."""
    try:
        ok = test()
    except AssertionError:
        ok = False
    assert not ok, "a planted error was not caught"


# 1. exact polynomials: a dictionary from exponents of (w, c, s, d, q) to integers
class Poly:
    def __init__(self, terms):
        todo, self.t = dict(terms), {}
        while todo:                                                     # reduce s^2 and q^2
            (w, c, s, d, q), k = todo.popitem()
            if k == 0:
                continue
            if s > 1 or q > 1:
                if s > 1:
                    new = ((w, c + 2, s - 2, d, q), k), ((w, c, s - 2, d, q), -k)
                else:
                    new = ((w, c, s, d + 2, q - 2), k), ((w, c, s, d, q - 2), -k)
                for e, v in new:
                    todo[e] = todo.get(e, 0) + v
            else:
                self.t[w, c, s, d, q] = self.t.get((w, c, s, d, q), 0) + k
        self.t = {e: v for e, v in self.t.items() if v}

    def __add__(self, o):
        o, t = poly(o), dict(self.t)
        for e, v in o.t.items():
            t[e] = t.get(e, 0) + v
        return Poly(t)

    def __mul__(self, o):
        o, t = poly(o), {}
        for e, v in self.t.items():
            for f, u in o.t.items():
                g = tuple(i + j for i, j in zip(e, f))
                t[g] = t.get(g, 0) + v * u
        return Poly(t)

    def __neg__(self):
        return self * -1

    def __sub__(self, o):
        return self + -poly(o)

    def __rsub__(self, o):
        return poly(o) - self

    __radd__, __rmul__ = __add__, __mul__

    def __eq__(self, o):
        return not (self - o).t

    def dx(self):
        """d/dx: c' = s, s' = c, d' = w q, q' = w d."""
        r = Poly({})
        for e, v in self.t.items():
            for i, j, extra in ((1, 2, 0), (2, 1, 0), (3, 4, 1), (4, 3, 1)):
                if e[i]:
                    f = list(e)
                    f[i] -= 1
                    f[j] += 1
                    f[0] += extra
                    r = r + Poly({tuple(f): v * e[i]})
        return r


def poly(a):
    return a if isinstance(a, Poly) else Poly({(0,) * 5: a})


w, c, s, d, q = (Poly({tuple(int(i == j) for j in range(5)): 1}) for i in range(5))
S, D = (1 + w * w) * s - 2 * w * q, 2 * w * (c - d)
P, R, H = c * d - 1, s * q, s * s
Z = 1 - w * w
K1, K2 = (1 + w * w) * R - 2 * w * P, Z * H - 2 * (P - w * R)
k = c * q - w * s * d


def identities(K1, K2, k):
    assert D.dx() * s - D * c == 2 * w * (P - w * R)                                        # (2)
    assert S * D.dx() - D * S.dx() == 2 * w * ((1 + 3 * w * w) * P - w * (3 + w * w) * R)   # (3)
    assert S * S - D * D == Z * Z * H + 8 * w * w * P - 4 * w * (1 + w * w) * R             # (4)
    N = (P - w * R) * (S * S - D * D) - Z * H * ((1 + 3 * w * w) * P - w * (3 + w * w) * R)
    assert N == 2 * w * K1 * K2                                                             # (5)
    assert K1.dx() == Z * k and k.dx() == Z * s * q and K2.dx() == 2 * Z * s * (c - d)      # (6)
    return True


assert identities(K1, K2, k)
must_fail(lambda: identities(K1 + w * w * w * R, K2, k))
must_fail(lambda: identities(K1, K2 + 1, k))
must_fail(lambda: identities(K1, K2, k + s))
print("1. the identities and derivatives in the proof are right (exact)")


# the means, straight from the definitions in the paper
def L(a, b):
    return a if a == b else (a - b) / (a.ln() - b.ln())


def Lw(v, a, b):
    if a == b or v == 0:
        return a
    if v == 1:
        return b
    g = a ** (1 - v) * b ** v
    return ((1 - v) / v * (a - g) + v / (1 - v) * (g - b)) / (a.ln() - b.ln())


def A(a, b):
    return (a + b) / 2


def nested(v, a, b):
    return L(Lw(v, a, b), Lw(1 - v, a, b))


# 2. the example
a, b, v = Dec(10), Dec(1), Dec("0.25")


def example(target):
    return abs(nested(v, a, b) - L(a, b) - Dec(target)) < Dec("5e-8")


assert example("0.0173327")                                             # (19) in the paper
must_fail(lambda: example("0.0173329"))
print(f"2. a = 10, b = 1, v = 1/4: L_v = {Lw(v, a, b):.6f}, L_(1-v) = {Lw(1 - v, a, b):.6f},")
print(f"   L(L_v, L_(1-v)) = {nested(v, a, b):.6f}, L(a,b) = {L(a, b):.6f},"
      f" difference {nested(v, a, b) - L(a, b):.7f}")

# 3. the theorem and the chains
TINY = Dec(10) ** -45
RATIOS = [Dec(r) for r in "1.0001 1.01 1.1 1.5 2 3 10 50 1000 1e6 1e12 1e30".split()]
VS = [Dec(i) / 40 for i in range(41)] + [Dec(r) for r in ".0001 .001 .499 .501 .999 .9999".split()]


def theorem(value, lower=lambda v, a, b: L(a, b)):
    """value(v,a,b) must exceed L(a,b), with equality only for v = 0, 1/2, 1."""
    n = 0
    for r in RATIOS:
        for a, b in ((r, Dec(1)), (Dec(1), r), (7 * r, Dec(7)), (Dec("0.3"), Dec("0.3") * r)):
            for v in VS:
                gap = value(v, a, b) / lower(v, a, b) - 1
                assert abs(gap) < Dec(10) ** -65 if v in (0, Dec("0.5"), 1) else gap > TINY
                n += 1
    return n


print("3. L(a,b) < L(L_v, L_(1-v)), and equality for v = 0, 1/2, 1:", theorem(nested), "cases")
must_fail(lambda: theorem(lambda v, a, b: nested(v, a, b) * (1 - Dec(10) ** -20)))
must_fail(lambda: theorem(lambda v, a, b: 2 * L(a, b) - nested(v, a, b)))
must_fail(lambda: theorem(lambda v, a, b: L(Lw(v, a, b), Lw(v, b, a) * (1 - v) + v * a)))
must_fail(lambda: theorem(lambda v, a, b: (Lw(v, a, b) * Lw(1 - v, a, b)).sqrt()))


def chains(mean):
    for r in RATIOS:
        for a, b in ((r, Dec(1)), (Dec(1), r)):
            for v in VS:
                p, q, e = Lw(v, a, b), Lw(1 - v, a, b), 1 + Dec(10) ** -65
                assert (p * q).sqrt() <= L(a, b) * e and L(a, b) <= mean(p, q) * e
                assert mean(p, q) <= A(p, q) * e <= A(a, b) * e * e
                assert mean(p, q) <= L((1 - v) * a + v * b, v * a + (1 - v) * b) * e <= A(a, b) * e * e
    return True


assert chains(L)
must_fail(lambda: chains(lambda p, q: (p * q).sqrt()))
must_fail(lambda: chains(lambda p, q: (p * p / 2 + q * q / 2).sqrt()))
print("   the two sharper chains are right in", 2 * len(RATIOS) * len(VS), "cases")


# 4. the formulas for the two means and the function Phi in the proof
def cosh(x):
    return (x.exp() + (-x).exp()) / 2


def sinh(x):
    return (x.exp() - (-x).exp()) / 2


def SD(w, x):
    return (1 + w * w) * sinh(x) - 2 * w * sinh(w * x), 2 * w * (cosh(x) - cosh(w * x))


def formula(flip=1):
    for x in (Dec("0.01"), Dec("0.5"), Dec(2), Dec(9)):
        for i in range(1, 20):
            w = Dec(i) / 20
            v, a, b, (S, D) = (1 - w) / 2, x.exp(), (-x).exp(), SD(w, x)
            f = x * (1 - w * w)
            assert abs(Lw(v, a, b) * f / (S + flip * D) - 1) < Dec(10) ** -60
            assert abs(Lw(1 - v, a, b) * f / (S - flip * D) - 1) < Dec(10) ** -60
            phi = D / ((1 - w * w) * sinh(x)) - ((S + D) / (S - D)).ln() / 2
            assert phi > 0
            assert (nested(v, a, b) > L(a, b)) == (phi > 0)
    return True


assert formula()
must_fail(lambda: formula(-1))
print("4. the formulas (1) for L_v and L_(1-v) are right (60 digits)")


# 5. the size of the gap for a close to b
def size(divisor):
    t = Dec("1e-6")                                                     # t = ln(a/b)
    for i in range(1, 20):
        w = Dec(i) / 20
        gap = nested((1 - w) / 2, t.exp(), Dec(1)) / L(t.exp(), Dec(1)) - 1
        assert abs(gap / (w * w * (1 - w * w) * t ** 4 / divisor) - 1) < Dec("1e-10")
    return True


assert size(960)
must_fail(lambda: size(961))
print("5. for a close to b the relative gap is about w^2 (1-w^2) ln(a/b)^4 / 960, w = 1 - 2v")
print("ALL TESTS PASS")

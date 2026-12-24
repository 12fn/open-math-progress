"""The functions of the paper in floating point and in exact arithmetic. Standard library only.
p(a) = P(Beta(a,b) <= (a-u)/(a+b-u)),  t = a-u > 0."""
from fractions import Fraction
from math import comb, cosh, exp, expm1, lgamma, log, pi, sinh, cos


# ---- the distribution function ----
def exact(a, b, u):
    """p(a) for integers a, b and a rational u: the chance of at least a successes in a+b-1 trials."""
    z, n = (a - Fraction(u)) / (a + b - Fraction(u)), a + b - 1
    return 1 - sum(comb(n, j) * z**j * (1 - z) ** (n - j) for j in range(a))


def cdf(z, x, a, b):
    """P(Beta(a,b) <= z), where x = 1-z."""
    if b == int(b) and b <= 2000:                    # finite sum with positive terms
        term = total = 1.0
        for j in range(int(b) - 1):
            term *= (a + j) / (j + 1) * x
            total += term
        return z**a * total
    if z > (a + 1) / (a + b + 2):
        return 1 - cdf(x, z, b, a)
    term = total = 1.0
    n = 0
    while term > 1e-18 * total:
        term *= (a + b + n) / (a + 1 + n) * z
        total += term
        n += 1
    return exp(a * log(z) + b * log(x) + lgamma(a + b) - lgamma(a + 1) - lgamma(b)) * total


def F(a, t, b):
    return cdf(t / (t + b), b / (t + b), a, b)


def p(a, b, u):
    return F(a, a - u, b)


def dlogp(a, b, u):
    """Derivative of log p for an integer b, from the finite sum."""
    t = a - u
    x, term, S, dS, H = b / (t + b), 1.0, 1.0, 0.0, 0.0
    for j in range(1, int(b)):
        term *= (a + j - 1) / j * x
        H += 1 / (a + j - 1)
        S += term
        dS += term * (H - j / (t + b))
    return log(t / (t + b)) + a * b / (t * (t + b)) + dS / S


def pgamma(a, u):
    """P(G <= a-u) for a gamma variable G with shape a, the limit of p for large b."""
    x, term, total, n = a - u, 1.0, 1.0, 1
    while term > 1e-18 * total:
        term *= x / (a + n)
        total += term
        n += 1
    return exp(a * log(x) - x - lgamma(a + 1)) * total


def U(a, b):
    """The shift u with p'(a) = 0. b = None: gamma law."""
    lo, hi = 0.0, min(a, .5) * (1 - 1e-12)
    for _ in range(60):
        m = (lo + hi) / 2
        d = dlogp(a, b, m) if b else pgamma(a + 1e-5, m) - pgamma(a - 1e-5, m)
        lo, hi = (m, hi) if d < 0 else (lo, m)
    return lo


# ---- quadrature ----
def legendre(n):
    out = []
    for i in range(1, n + 1):
        x = cos(pi * (i - .25) / (n + .5))
        for _ in range(20):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            d = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / d
        out.append(((1 + x) / 2, 1 / ((1 - x * x) * d * d)))
    return out                                       # nodes and weights on (0,1)


GL = legendre(32)


def gauss(f, a, b, panels=1):
    h = (b - a) / panels
    return h * sum(w * f(a + h * (i + x)) for i in range(panels) for x, w in GL)


def tanh_sinh(n=70):
    out = []
    for k in range(-n, n + 1):
        g = pi / 2 * sinh(3.2 * k / n)
        lo, hi = 1 / (1 + exp(-2 * g)), 1 / (1 + exp(2 * g))
        out.append((lo, hi, pi * cosh(3.2 * k / n) * lo * hi * 3.2 / n))
    return out                                       # x, 1-x, weight on (0,1)


TS = tanh_sinh()


# ---- the integrals of the paper ----
def ratio(a, t, b, swap=False):
    """R(a,t) as a double integral, with s = y r. swap plants an error (t and b exchanged in D)."""
    A, B = (b, t) if swap else (t, b)
    total = 0.0
    for y, y1, wy in TS:
        f = y ** (a + b - 1) * wy
        total += f * sum(w * r ** (a - 1) / (A * (y1 + y * r1) + B * y1) for r, r1, w in TS)
    return t * (t + b) * total


def W(h, z):
    """The solution x of x + h(1-e^-x) = z."""
    x = z / (1 + h)
    for _ in range(60):
        new = x - (x - h * expm1(-x) - z) / (1 + h * exp(-x))
        if not new > 0:
            new = x / 2
        if abs(new - x) < 1e-15 * (1 + x):
            return new
        x = new
    return x


def P(q, X, u, panels=2):
    def f(w):
        m = -expm1(-w)
        return exp(-u * w) / (m + (X - w) * exp(-W((X - w) / m, q)))
    return gauss(f, 0, X, panels)


def J_definition(X, b, u):
    return gauss(lambda q: exp(-b * q) * (P(q, X, u) - 1), 0, X, 2)


def J(X, b, u):
    """J_b(X) from the formula with the variable n of Case B; w = (1-n m)^b removes the singularity."""
    def outer(om):
        m = -expm1(-om)
        return exp(-u * om) / (b * m) * gauss(lambda w: exp(-b * (X - om) * (1 - w ** (1 / b)) / m), exp(-b * om), 1)
    return gauss(outer, 0, X, 2) + expm1(-b * X) / b


def Q(X, z, u):
    """K J_0/X^2 from the definitions of K, J_0 and M, by a quadrature in omega."""
    g = lambda x: x * exp(-u * x) / -expm1(-x) - 1
    J0 = gauss(g, 0, X, 4)
    num = den = 0.0
    for i in range(16):
        for x, w in GL:
            om = X * (i + x) / 16
            m = -expm1(-om)
            h = (X - om) / m
            r, s = 1 / (1 + h * exp(-W(h, z * X))), 1 / (1 + h * exp(-om))
            k = w * exp(-u * om) * r * r * (1 - r) / m
            den += k
            num += k * (s * (1 - u - s) + z * r * (2 - 3 * r))
    return (2 / X - g(X) / J0 + num / den) * J0 / X**2

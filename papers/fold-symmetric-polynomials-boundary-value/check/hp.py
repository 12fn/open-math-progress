"""High precision numbers for check.py: sine, cosine, pi and a quadrature rule on top of the module decimal.
Standard library only."""
from decimal import Decimal as D, getcontext, localcontext

getcontext().prec = 60


def _pi():
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    def arctan_inverse(n):
        total, power, k = D(0), D(1) / n, 0
        while abs(power) > D(10) ** -(getcontext().prec + 5):
            total += power / (2 * k + 1) * (-1) ** k
            power /= n * n
            k += 1
        return total
    with localcontext() as c:
        c.prec += 10
        value = 16 * arctan_inverse(5) - 4 * arctan_inverse(239)
    return +value


PI = _pi()


def sin(x):
    """Taylor series after division of the argument by 3^k, then sin 3y = 3 sin y - 4 sin^3 y."""
    x = D(x)
    with localcontext() as c:
        c.prec += 10
        k = 0
        while abs(x) > D("0.05"):
            x /= 3
            k += 1
        term, total, j = x, x, 1
        while term and abs(term) > abs(total) * D(10) ** -c.prec:
            term *= -x * x / ((j + 1) * (j + 2))
            total += term
            j += 2
        for _ in range(k):
            total = 3 * total - 4 * total ** 3
    return +total


def cos(x):
    return 1 - 2 * sin(D(x) / 2) ** 2


def sinh(x):
    x = D(x)
    if abs(x) > 1:
        return (x.exp() - (-x).exp()) / 2
    term, total, j = x, x, 1
    while term and abs(term) > abs(total) * D(10) ** -(getcontext().prec + 5):
        term *= x * x / ((j + 1) * (j + 2))
        total += term
        j += 2
    return total


def cosh(x):
    return 1 + 2 * sinh(D(x) / 2) ** 2


def integral(f, at_zero, step=D("0.2"), end=D(160)):
    """Integral over (0, oo) of an even function that is analytic for |Im s| < pi and decays exponentially.
    The trapezoidal rule with step h has an error of order exp(-2 pi^2/h)."""
    total, k = at_zero / 2, 1
    while k * step <= end:
        total += f(k * step)
        k += 1
    return total * step


def integral_slow(f, step=D("0.05")):
    """Integral over (0, oo) of a smooth function that decays only like a power: s = exp((pi/2) sinh t)."""
    total = D(0)
    for k in range(-95, 96):
        t = k * step
        s = (PI / 2 * sinh(t)).exp()
        total += f(s) * s * PI / 2 * cosh(t)
    return total * step

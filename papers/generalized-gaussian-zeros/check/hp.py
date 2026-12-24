"""The characteristic function phi_p of the density c_p exp(-|x|^p/2), with error bounds, on top of the module decimal.
phi_p(t) = sum_k (-1)^k a_k t^(2k),   a_k = E X^(2k)/(2k)! = 2^(2k/p) Gamma((2k+1)/p) / (Gamma(1/p) (2k)!).
The series loses digits for large t: its terms are as large as M(t) = E cosh(tX). So all numbers have 280 digits, and every
value comes with a bound for its error: (number of operations) * M(t) * 10^-278, plus twice the last term used.
Standard library only. p is a Fraction or an integer."""
from decimal import Decimal as D, getcontext
from fractions import Fraction

DIGITS = 280
getcontext().prec = DIGITS
UNIT = D(10) ** (2 - DIGITS)


def dec(x):
    x = Fraction(x)
    return D(x.numerator) / D(x.denominator)


def _pi():
    """Machin: pi = 16 arctan(1/5) - 4 arctan(1/239)."""
    def arctan_inverse(n):
        total, power, k = D(0), D(1) / n, 0
        while abs(power) > UNIT / 10 ** 6:
            total += power / (2 * k + 1) * (-1) ** k
            power /= n * n
            k += 1
        return total
    return 16 * arctan_inverse(5) - 4 * arctan_inverse(239)


PI = _pi()


def sin(x):
    """Taylor series after division by 3^k, then sin 3y = 3 sin y - 4 sin^3 y."""
    x, k = D(x), 0
    while abs(x) > D("0.05"):
        x /= 3
        k += 1
    term, total, j = x, x, 1
    while abs(term) > UNIT / 10 ** 6:
        term *= -x * x / ((j + 1) * (j + 2))
        total += term
        j += 2
    for _ in range(k):
        total = 3 * total - 4 * total ** 3
    return total


def cos(x):
    return sin(D(x) + PI / 2)


_gamma = {}


def gamma(x):
    """Gamma(x) for rational x > 0. For 0 < x <= 1: the integral over (0, N) as a series with positive terms, N = 700.
    The integral over (N, oo) is at most exp(-N) < 10^-304."""
    x = Fraction(x)
    if x > 1:
        return dec(x - 1) * gamma(x - 1)
    if x not in _gamma:
        y, N = dec(x), D(700)
        term, total, n = 1 / y, 1 / y, 1
        while n < 700 or term > total * UNIT / 10 ** 6:
            term *= N / (y + n)
            total += term
            n += 1
        _gamma[x] = total * N ** y * (-N).exp()
    return _gamma[x]


_fact = [1]


def factorial(n):
    while len(_fact) <= n:
        _fact.append(_fact[-1] * len(_fact))
    return _fact[n]


_coefficients = {}


def coefficient(p, k):
    """a_k"""
    p = Fraction(p)
    a = _coefficients.setdefault(p, [])
    if len(a) <= k:
        root, first, value = D(2) ** dec(2 / p), 1 / gamma(1 / p), {}
        for j in range(len(a), k + 60):
            x = (2 * j + 1) / p
            r = x - (x.numerator - 1) // x.denominator              # in (0, 1]
            if r not in value:
                value[r] = [r, gamma(r)]
            while value[r][0] < x:                                  # Gamma(y + 1) = y Gamma(y)
                value[r][1] *= dec(value[r][0])
                value[r][0] += 1
            a.append(root ** j * value[r][1] * first / factorial(2 * j))
    return a[k]


def phi(p, t, order=0):
    """The derivative of phi_p of the given order at t >= 0, and a bound for the error."""
    t = D(t)
    total, size, k, square = D(0), D(0), (order + 1) // 2, t * t
    power, last = t ** (2 * k - order) if 2 * k > order else D(1), None
    while True:
        term = coefficient(p, k) * power * (factorial(2 * k) // factorial(2 * k - order))
        total += -term if k % 2 else term
        size += term
        if last is not None and term <= size * UNIT and 2 * term <= last:       # the ratio of the terms decreases
            return total, (10 * k + 100) * size * UNIT + 2 * term
        power, last = power * square, term
        k += 1


def moment(p, j):
    """E |X|^j"""
    p = Fraction(p)
    return D(2) ** dec(j / p) * gamma((j + 1) / p) / gamma(1 / p)


def sign(p, t, order=0):
    """The sign of the derivative, certified by the error bound."""
    v, e = phi(p, t, order)
    if abs(v) <= e:
        raise ArithmeticError(f"sign not certain: p={p}, t={t:.10}")
    return 1 if v > 0 else -1


def zero(p, a, b, width=D(10) ** -40):
    """A zero in [a, b], where phi_p changes its sign. Newton with bisection; at the end the change of sign is certified."""
    sa = sign(p, a)
    if sa == sign(p, b):
        raise ArithmeticError("no change of sign")
    x = (a + b) / 2
    for _ in range(300):
        v, e = phi(p, x)
        if abs(v) <= e:
            break
        if (v > 0) == (sa > 0):
            a = x
        else:
            b = x
        y = x - v / phi(p, x, 1)[0]
        if not a < y < b:
            y = (a + b) / 2
        done, x = abs(y - x) < width / 100, y
        if done:
            break
    if sign(p, x - width) != sa or sign(p, x + width) != -sa:
        raise ArithmeticError("zero not certified")
    return x


def phi_complex(p, x, y, terms=10 ** 9):
    """phi_p(x + iy) as a pair of numbers; no error bound."""
    u, v = x * x - y * y, 2 * x * y                                 # the square
    size, a, b, su, sv, k = abs(u) + abs(v), D(1), D(0), D(0), D(0), 0
    while True:
        q = coefficient(p, k)
        su, sv = su + q * a, sv + q * b
        if q * size ** k < UNIT or k > terms:
            return su, sv
        a, b, k = -(a * u - b * v), -(a * v + b * u), k + 1

"""Verify threshold brackets and sharp ratios by integer arithmetic. See proof.md §8."""
import json
from math import isqrt
import sys


def require(cond, reason):
    if not cond:
        raise ValueError(reason)


class Interval:
    """All endpoints are integer multiples of 1/Q, set once per record."""
    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "interval")
        self.lo = lo
        self.hi = hi

    def __add__(a, b):
        return Interval(a.lo + b.lo, a.hi + b.hi)

    def __neg__(a):
        return Interval(-a.hi, -a.lo)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        z = (a.lo*b.lo, a.lo*b.hi, a.hi*b.lo, a.hi*b.hi)
        return Interval(min(z)//Q, -((-max(z))//Q))

    def div(a, d):
        require(type(d) is int and d > 0, "divisor")
        return Interval(a.lo//d, -((-a.hi)//d))

    def scale(a, d):
        require(type(d) is int and d >= 0, "scale")
        return Interval(a.lo*d, a.hi*d)


def num(n):
    return Interval(n*Q, n*Q)


def expminus(t):
    # Bracket by consecutive even and odd partial sums at a reduced argument.
    require(t.lo >= 0, "negative time")
    b = isqrt(Q.bit_length()) + 1
    r = (t.hi//Q + 1).bit_length() + b
    z = t.div(1 << r)
    require(z.hi <= Q, "Taylor domain")
    one = num(1)

    def partial(n):
        y = one
        for i in range(n, 0, -1):
            y = one - (y*z).div(i)
        return y
    n = b + b % 2
    y = Interval(partial(n+1).lo, partial(n).hi)
    for _ in range(r):
        y = y*y
    return y


def evaluate(coeff, t):
    # sum coeff[i] * t**i / i!
    y = num(0)
    for i in range(len(coeff)-1, -1, -1):
        y = coeff[i] + (t*y).div(i+1)
    return y


def residual(k, C, brackets):
    require(len(brackets) == k-1, "wrong number of deadlines")
    D = [num(k-i) for i in range(k)]
    H = [num(k+1-i) for i in range(k)]
    poly = []
    prev = None
    for m, (lo, hi) in enumerate(brackets, 1):
        t = Interval(lo, hi)
        require(0 < lo < hi and (prev is None or hi < prev), "threshold order")
        prev = lo
        cost = C.scale(m)

        def score(x):
            z = expminus(x)
            return evaluate(poly, x) + z*(z*evaluate(H, x) - cost)

        require(score(Interval(lo, lo)).lo > 0, ("lower deadline", k, m))
        require(score(Interval(hi, hi)).hi < 0, ("upper deadline", k, m))
        z = expminus(t)
        J = evaluate([num(0)] + poly, t)
        constant = z*(cost - z*evaluate(D, t)) + J
        poly = [constant] + [-v for v in poly]
    return num(k+1) - C.scale(k) + poly[0]


def verify(record):
    global Q
    k, digits, a, precision, left, right = record
    require(all(type(n) is int for n in record[:4]), "parameters")
    require(k >= 2 and digits > 0 and precision > 0, "domain")
    Q = 10**precision
    den = 10**digits
    require(0 < a < a+1 < den, "ratio range")
    require(residual(k, num(den).div(a), left).hi < 0, "lower ratio")
    require(residual(k, num(den).div(a+1), right).lo > 0, "upper ratio")
    return f"k={k}  0.{a:0{digits}d} < rho < 0.{a+1:0{digits}d}"


if __name__ == '__main__':
    with open(sys.argv[1] if len(sys.argv) > 1 else 'thresholds.json') as file:
        records = json.load(file)
    require(records, "empty")
    for row in records:
        print(verify(row))

"""Rational reference brackets for the angle in sing.transform, standard library."""
from fractions import Fraction as Q
from functools import lru_cache


@lru_cache(maxsize=64)
def _piece(l, r, bits):
    # l,r in [0,1] at distance <= 1/8. Tangent subtraction and
    # 9*sqrt(18)*atan(sqrt(18)*t), expanded over Q.
    x, y = l-Q(2,3), r-Q(2,3)
    exact = 162*(y/(1+18*y*y)-x/(1+18*x*x))
    t = (r-l)/(1+18*x*y)
    z = -18*t*t
    if not -1 < z <= 0:
        raise ArithmeticError("angle reduction failed")
    term = 162*t
    n = 1
    total = exact
    while True:
        total += term/n
        term *= z
        n += 2
        # Round outwards to bound denominator growth between subintervals.
        scale = 1 << (bits+10)
        if abs(term)*scale <= n:
            a = total*scale
            m = a.numerator//a.denominator
            return Q(m-1, scale), Q(m+2, scale)


def _mass(end, bits):
    l = low = high = Q(0)
    while l < end:
        r = min(l+Q(1,8), end)
        a, b = _piece(l, r, bits)
        low += a
        high += b
        l = r
    return low, high


def direction(u, bits=50):
    """Enclose s=Du on endpoint, v on vertex. Returns (label, low, high).

    Precision is absolute, in bits. An unresolved comparison at the
    branch cut raises ArithmeticError and can be retried at higher precision.
    """
    u = Q(u)
    if not 0 < u < 1 or type(bits) is not int or bits < 1:
        raise ValueError("need 0<u<1 and a positive precision")
    a, b = _mass(Q(1), bits)
    a += 12
    b += 12
    if u*b <= 12:
        return "endpoint", u*a, u*b
    if u*a <= 12:
        raise ArithmeticError("increase bits to separate from the seam")
    lo, hi = Q(0), Q(1)
    for _ in range(bits):
        mid = (lo+hi)/2
        l, r = _mass(mid, bits)
        l -= (1-u)*b
        r -= (1-u)*a
        if l > 0:
            hi = mid
        elif r < 0:
            lo = mid
        else:
            # derivative of J is at least four throughout [0,1].
            lo, hi = max(lo, mid-r/4), min(hi, mid-l/4)
            break
    return "vertex", lo, hi

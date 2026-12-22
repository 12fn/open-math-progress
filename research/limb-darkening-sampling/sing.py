"""Sing (c2,c3,c4) prior for Kipping conditions I–III. Python 3.11+."""
from fractions import Fraction
import math
import random

# Rounded from the independently checked enclosure.
D = 125.480252952049730666500386533562
_SPLIT = 12.0 / D
_K = math.sqrt(18.0)


def _unit(x, power=1):
    x = float(x)
    if not 0.0 <= x <= 1.0:
        raise ValueError("expected a finite value in [0,1]")
    # At zero, move u, cbrt(w) or sqrt(h) one half-ulp at 1 inward.
    if x == 0:
        return 2.0**(-53*power)
    return min(x, 1.0 - 2.0**-53)


def physical(c2, c3, c4):
    """Check the strict inequalities exactly on the represented numbers."""
    c2, c3, c4 = float(c2), float(c3), float(c4)
    if not all(map(math.isfinite, (c2, c3, c4))):
        return False
    a, b, c = Fraction(c2), -3 * Fraction(c3) / 4, 2 * Fraction(c4)
    return (b > 0 and a - 4*b/3 + c/2 < 1 and
            (a - 2*b + c > 0 if c <= b else a*c > b*b))


def _integral(l, r):
    # J(r)-J(l), factoring the rational difference. atan2 keeps the
    # correct branch even when the product of the two arguments is < -1.
    x, y = _K*(l-2/3), _K*(r-2/3)
    delta = _K*(r-l)
    return 9*_K * (math.atan2(delta, 1+x*y) +
                   delta*(1-x*y)/((1+x*x)*(1+y*y)))


def _vertex_bracket(u):
    """Numerical bisection for the vertex direction. See checks/certified.py for bounds."""
    u = _unit(u)
    if u < _SPLIT:
        raise ValueError("endpoint branch")
    # Compare from the nearer endpoint in probability, limiting cancellation.
    from_left = u > (1+_SPLIT)/2
    level = D*(1-u) if from_left else D*(u-_SPLIT)
    lo, hi = 0., 1.
    for _ in range(60):
        mid = (lo+hi)*0.5
        if mid == lo or mid == hi:
            break
        below = (_integral(0., mid) < level if from_left
                 else _integral(mid, 1.) > level)
        if below:
            lo = mid
        else:
            hi = mid
    return lo, hi


def transform(u, w, h):
    """Closed cube to (c2,c3,c4). No extra Jacobian for a uniform cube prior.

    Move endpoints inward. Repair roundoff deterministically, without resampling.
    """
    u, w, h = _unit(u), _unit(w, 3), _unit(h, 2)
    r = math.cbrt(w)
    p = r*math.sqrt(h)
    if u <= _SPLIT:
        s = D*u
        y = (2*s/3)*p
        x = (s/3-1)*p
    else:
        lo, hi = _vertex_bracket(u)
        v = (lo+hi)*0.5
        x = p/(2*((v-2/3)**2 + 1/18))
        y = (8/3)*v*x
    result = math.fsum((r, y, -x)), -y, x
    if physical(*result):
        return result

    # The strict region is convex (linear tests at every mu). Move a
    # rounded boundary point slightly toward a known interior point at
    # the same scale. At weight 1 the sum is 3r/8 and min slope is 5r/16.
    anchor = r/2, -r/8, 0.0
    for weight in (2.0**-46, 2.0**-40):
        adjusted = tuple((1-weight)*a + weight*b for a, b in zip(result, anchor))
        if physical(*adjusted):
            return adjusted
    return anchor


def draw(rng=random):
    """Consume exactly three values from a random.Random-like source."""
    return transform(rng.random(), rng.random(), rng.random())

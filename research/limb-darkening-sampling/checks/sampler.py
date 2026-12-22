"""Exercise cube faces, neighbours, the join and the three-call interface."""
import itertools
import math
from fractions import Fraction
import sing
from certified import direction


class Stream:
    def __init__(self, values):
        self.random = iter(values).__next__


def verify(inputs):
    out = sing.transform(*inputs)
    assert out == sing.draw(Stream(inputs))
    assert all(math.isfinite(x) for x in out)
    # Unmodified tests in the original coordinates, using exact dyadics.
    a, b, c = map(Fraction, out)
    assert 0 < a+b+c < 1 and 2*a+3*b+4*c > 0 and a > 0 and b < 0 and c > -1
    if c and -1 < 3*b/(8*c) < 0:
        assert 32*a*c > 9*b*b
    return out


edge = [0., math.ulp(0.), 2**-53, .5, 1-2**-50, math.nextafter(1., 0.), 1.]
join = 12 / sing.D
directions = edge + [math.nextafter(join, 0.), join, math.nextafter(join, 1.)]
count = 0
for point in itertools.product(directions, edge, edge):
    out = verify(point)
    # The inward convention should approximate the limiting map on faces.
    u, w, h = point
    assert abs(math.fsum(out)-math.cbrt(w)) < 1e-12
    if u in (0, 1) or h == 0:
        assert abs(out[1]) < 1e-12
    if w == 0:
        assert max(map(abs, out)) < 1e-12
    count += 1
# Bisection against rational brackets across the whole vertex branch. The first
# steps 3/4 (from the left) and 1/2 (from the right) meet 1+x*y = 0 in _integral.
for k in range(7, 64):
    _, lo, hi = direction(Fraction(k, 64))
    a, b = map(Fraction, sing._vertex_bracket(k/64))
    assert max(abs(a-lo), abs(b-hi)) < Fraction(1, 2**44), k

out = verify((1.5/sing.D, .125, .25))
assert math.dist(out, (.875, -.25, -.125)) < 1e-14
for bad in [-math.ulp(0.), math.nextafter(1., 2.), math.nan, math.inf, -math.inf]:
    for i in range(3):
        args = [.5]*3
        args[i] = bad
        try:
            sing.transform(*args)
        except ValueError:
            continue
        raise AssertionError(args)
print(f"Sampler passed {count} triples including all corners, faces and join, example and invalid inputs.")

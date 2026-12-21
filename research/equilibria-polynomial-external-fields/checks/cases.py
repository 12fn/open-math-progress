"""Integer inputs. Polynomial triples mean coefficient, x exponent, y exponent.
Coordinates x=z-1, y=w-1. Sites in these coordinates are (0,0) and (1,1).
The two lists of (p,q,m) use the same order.
"""
MIX = ((3, 2, 2), (2, 1, 7))
CASES = {}


def standard(d, u, v, powers=MIX):
    f = [(1, d, 0), (u, 0, d), (3, 0, 0)]
    g = [(v, d, 0), (4, 0, d), (3, 0, 0)]
    if d >= 2:
        f += [(1, 1, 0), (2, 0, 1)]
        g += [(2, 1, 0), (1, 0, 1)]
    if d >= 3:
        f.append((2, 0, d-1))
        g.append((2, d-1, 0))
    CASES[f'd{d}_u{u}_v{v}'] = powers, f, g


for degree in (1, 2):
    for fw in (0, 2):
        for gz in (0, 5):
            standard(degree, fw, gz)
standard(3, 0, 0, ((3, 2, 2), (5, 2, 3)))
standard(4, 2, 0, ((3, 2, 2), (4, 3, -3)))
CASES['site'] = (MIX,
    [(1, 2, 0), (2, 0, 2), (1, 1, 0)],
    [(5, 2, 0), (4, 0, 2), (1, 1, 0)])
CASES['repeated'] = (MIX,
    [(1, 2, 0), (2, 0, 2), (1, 1, 0), (-12, 0, 1), (18, 0, 0)],
    [(5, 2, 0), (4, 0, 2), (2, 1, 0), (-13, 0, 1), (18, 0, 0)])
CASES['singular'] = (((3, 2, 256), (2, 1, 196)),
    [(1, 2, 0), (2, 0, 2), (-10, 1, 0), (-100, 0, 0)],
    [(-4, 2, 0), (-2, 0, 2), (-64, 1, 0), (54, 0, 1), (-100, 0, 0)])
CASES['outside'] = (MIX,
    [(1, 1, 0), (2, 0, 1), (3, 0, 0)],
    [(3, 1, 0), (6, 0, 1), (3, 0, 0)])

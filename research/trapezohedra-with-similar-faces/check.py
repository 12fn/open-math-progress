"""Tests for the page on trapezohedra with similar faces. Standard library only.

Exact arithmetic for the algebra and for the solid with n = 3, floating point for the scan over n.
Every failed test stops the program with a non-zero exit code (no 'assert' is used).
"""
import math
import sys
from fractions import Fraction as F
from itertools import product


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# r = 1, s = u, C = cos(pi/n), X = K^2.   (1) X*d1 = n1   (2) X*d2 = n2
def eq(u, C):
    return ((1 - 2 * u * C) * (u - C) ** 2, u * u * C * C - (u - C) ** 2,
            u * (u - 2 * C) * (1 - u * C) ** 2, C * C - (1 - u * C) ** 2)


def product_form(u, C):
    return (1 - C * C) * (u * u - 1) * (C * u * u - u + C) * (C * u * u - (1 + 2 * C * C) * u + C)


def algebra():
    # both sides have degree at most 8 in u and in C, so 9 x 9 points prove the identity
    pts = [F(k, 7) for k in range(1, 10)]
    for u, C in product(pts, pts):
        n1, d1, n2, d2 = eq(u, C)
        need(n1 * d2 - n2 * d1 == product_form(u, C), "elimination identity")
        q = lambda x: C * x * x - (1 + 2 * C * C) * x + C
        need(q(C / (1 + C)) == C * C * (1 - 2 * C * C) / (1 + C) ** 2, "value at C/(1+C)")
        need(d1 == ((1 + C) * u - C) * (C - (1 - C) * u), "factors of d1")
        # (1) and (2) from the side lengths, for a free value X of K^2
        if u != C and u * C != 1:
            X = F(3, 5)
            l2, c2, m2 = 1 + X * C * C / (u - C) ** 2, X + 1 + u * u - 2 * u * C, u * u + X * (u * C / (1 - u * C)) ** 2
            need((u * u * l2 - c2) * (u - C) ** 2 == X * d1 - n1, "equation (1)")
            need((m2 - u * u * c2) * (1 - u * C) ** 2 == u * u * (X * d2 - n2), "equation (2)")
    print("elimination identity: exact, on 9 x 9 rational points, which proves it (degree at most 8)")


class Q5:                                         # numbers a + b*sqrt(5)
    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, Q5) else Q5(x)

    def __add__(self, o):
        o = Q5.of(o)
        return Q5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = Q5.of(o)
        return Q5(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = Q5.of(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        o = Q5.of(o)
        return (self.a, self.b) == (o.a, o.b)

    __radd__ = __add__
    __rmul__ = __mul__

    def __rsub__(self, o):
        return Q5.of(o) - self


def solid_three():
    """Scaled coordinates: 2*(x, y/sqrt3, z), so that all entries are in Q(sqrt5)."""
    u, g = Q5(F(3, 2), F(-1, 2)), Q5(F(-1, 2), F(1, 2))      # u = 0.381966..., g = 0.618034...
    need(u * u - 3 * u + 1 == 0 and g * g == u, "u and g")
    ring = [(Q5(2), Q5(0)), (Q5(1), Q5(1)), (Q5(-1), Q5(1)), (Q5(-2), Q5(0)), (Q5(-1), Q5(-1)), (Q5(1), Q5(-1))]
    P = [(*ring[2 * k], Q5(0)) for k in range(3)]
    Q = [(ring[2 * k + 1][0] * u, ring[2 * k + 1][1] * u, 2 * g) for k in range(3)]
    A, B = (Q5(0), Q5(0), 2 * (3 - u)), (Q5(0), Q5(0), 4 * u)

    def d2(p, q):                                 # four times the squared distance
        x, y, z = (q[i] - p[i] for i in range(3))
        return x * x + 3 * y * y + z * z

    def flat(p, q, r, s):
        a, b, c = ([v[i] - p[i] for i in range(3)] for v in (q, r, s))
        return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0])) == 0

    for k in range(3):
        up, low = (A, P[k], Q[k], P[(k + 1) % 3]), (P[k], Q[k], B, Q[k - 1])
        need(flat(*up) and flat(*low), "plane faces")
        for i, j, factor in ((0, 1, u * u), (1, 2, u * u), (2, 3, u * u), (3, 0, u * u), (1, 3, u * u), (0, 2, u)):
            need(d2(low[i], low[j]) == factor * d2(up[i], up[j]), "lengths")
    num = lambda x: float(x.a) + float(x.b) * math.sqrt(5)
    print("n = 3, exact: radii 1 and %.6f, heights P 0, Q %.6f, B %.6f, A %.6f" % (num(u), num(g), num(2 * u), num(3 - u)))
    show = lambda p, q: math.sqrt(num(d2(p, q))) / 2
    print("  dart: sides %.4f %.4f, cross diagonal %.4f, other diagonal %.4f"
          % (show(A, P[0]), show(P[0], Q[0]), show(P[0], P[1]), show(A, Q[0])))
    print("  kite: sides %.4f %.4f, cross diagonal %.4f, other diagonal %.4f"
          % (show(P[0], Q[0]), show(Q[0], B), show(Q[0], Q[2]), show(P[0], B)))
    print("  ratios: sides and cross diagonal %.6f, other diagonal %.6f, so the faces are not similar" % (num(u), num(g)))


def scan():
    """Without the elimination: look for u < 1 at which both formulas for K^2 are positive."""
    hits = {}
    for n in range(3, 151):
        C = math.cos(math.pi / n)
        for i in range(1, 4000):
            u = i / 4000 + 1e-7
            n1, d1, n2, d2 = eq(u, C)
            if d1 and d2 and n1 / d1 > 0 and n2 / d2 > 0:
                hits[n] = hits.get(n, 0) + 1
    need(list(hits) == [3], "scan")
    print("scan of 3999 values u < 1 for each n from 3 to 150: both formulas for K^2 are positive only for n = 3")


def twisted():
    """All 8 ways to match the faces A P Q P' and B Q' P Q (sides l c1 c2 l and m c2 c1 m), in logarithms."""
    names = ("q", "l", "m", "c1", "c2")
    up, low = ("l", "c1", "c2", "l"), ("m", "c2", "c1", "m")

    def rank(rows):
        rows, r = [list(map(F, x)) for x in rows], 0
        for col in range(5):
            p = next((i for i in range(r, len(rows)) if rows[i][col]), None)
            if p is None:
                continue
            rows[r], rows[p] = rows[p], rows[r]
            for i in range(len(rows)):
                if i != r and rows[i][col]:
                    f = rows[i][col] / rows[r][col]
                    rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
            r += 1
        return r

    vec = lambda **k: [k.get(x, 0) for x in names]
    kinds = []
    for turn, mirror in product(range(4), (1, -1)):
        rows = []
        for i in range(4):
            row = vec(q=1)
            row[names.index(up[i])] += 1
            row[names.index(low[(turn + mirror * i) % 4])] -= 1
            rows.append(row)
        same = lambda extra: rank(rows + [extra]) == rank(rows)
        kinds.append("q = 1" if same(vec(q=1)) else "c1 = c2" if same(vec(c1=1, c2=-1)) else "open")
    need(kinds.count("q = 1") == 6 and kinds.count("c1 = c2") == 2, "twisted solids")
    print("twisted solids: of the 8 ways to match the faces, 6 force ratio 1 and 2 force c1 = c2")


def star():
    C = math.cos(2 * math.pi / 5)
    u = (1 / C - math.sqrt(1 / C ** 2 - 4)) / 2
    n1, d1, n2, d2 = eq(u, C)
    X = n1 / d1
    k = math.sqrt(X)
    at = lambda rad, turn, h: (rad * math.cos(2 * math.pi * turn / 5), rad * math.sin(2 * math.pi * turn / 5), h)
    P, P2, Q, Q0 = at(1, 0, 0), at(1, 2, 0), at(u, 1, -k), at(u, -1, -k)
    A, B = (0, 0, k * C / (u - C)), (0, 0, -k - k * u * C / (1 - u * C))
    up, low = (A, P, Q, P2), (P, Q, B, Q0)
    d = math.dist
    ratios = [d(low[i], low[j]) / d(up[i], up[j]) for i in range(4) for j in range(i)]
    need(all(abs(x - u) < 1e-12 for x in ratios) and A[2] > 0 and u * C < 1, "star solid")
    print("star form with a five-pointed star: u = %.5f, all six distances have this ratio (rounded to 12 digits)" % u)


if __name__ == "__main__":
    algebra()
    solid_three()
    scan()
    twisted()
    star()
    print("ALL TESTS PASS")

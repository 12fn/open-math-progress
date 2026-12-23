"""Checks for README.md and PROOF.md. Exact arithmetic with integers and fractions, standard library only.
Stops with a message at the first failure."""
import random
import sys
from fractions import Fraction as F


def need(ok, what):
    if not ok:
        print("FAILED:", what)
        sys.exit(1)


# ---------- Part 1: the identities of PROOF.md, for all values of the letters ----------
class Poly:
    """Polynomials with integer coefficients in p, q, r, k, X, Y, Z: a table exponents -> coefficient."""

    def __init__(self, t):
        self.t = {e: c for e, c in t.items() if c}

    def __add__(self, o):
        o, t = poly(o), dict(self.t)
        for e, c in o.t.items():
            t[e] = t.get(e, 0) + c
        return Poly(t)

    def __neg__(self):
        return Poly({e: -c for e, c in self.t.items()})

    def __sub__(self, o):
        return self + (-poly(o))

    def __rsub__(self, o):
        return poly(o) - self

    def __mul__(self, o):
        t = {}
        for e, c in self.t.items():
            for f, d in poly(o).t.items():
                g = tuple(i + j for i, j in zip(e, f))
                t[g] = t.get(g, 0) + c * d
        return Poly(t)

    __radd__, __rmul__ = __add__, __mul__

    def __eq__(self, o):
        return not (self - o).t

    def at(self, P):
        """Put the three coordinates of P in the place of X, Y, Z."""
        s = poly(0)
        for e, c in self.t.items():
            m = Poly({e[:4] + (0, 0, 0): c})
            for v, i in zip(P, e[4:]):
                for _ in range(i):
                    m = m * v
            s = s + m
        return s


def poly(z):
    return z if isinstance(z, Poly) else Poly({(0,) * 7: z})


p, q, r, k, X, Y, Z = (Poly({tuple(int(i == j) for j in range(7)): 1}) for i in range(7))
a, b, c = p * Y - Z, q * Z - X, r * X - Y                                       # AD, BE, CF
for f, points in ((a, ((1, 0, 0), (0, 1, p))), (b, ((0, 1, 0), (q, 0, 1))), (c, ((0, 0, 1), (1, r, 0)))):
    need(all(f.at(P) == 0 for P in points), "AD, BE, CF")
a1 = (1 + q * r) * a + r * (1 - p) * X                                          # DN
b1 = (1 + r * p) * b + p * (1 - q) * Y                                          # EQ
c1 = (1 + k * p * q) * c + q * (k - r) * Z                                      # FP
N, Q, P = (1 + q * r, r, r), (p, 1 + r * p, p), (q, k * q, 1 + k * p * q)
for f, points in ((a1, ((0, 1, p), N)), (b1, ((q, 0, 1), Q)), (c1, ((1, r, 0), P))):
    need(all(f.at(V) == 0 for V in points), "DN, EQ, FP")


def det(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0]) + u[2] * (v[0] * w[1] - v[1] * w[0]))


need(det((q, 0, 1), (1, r, 0), N) == 0 and N[1] == N[2], "N on EF and AK")
need(det((0, 1, p), (1, r, 0), Q) == 0 and Q[0] == Q[2], "Q on DF and BL")
need(det((0, 1, p), (q, 0, 1), P) == 0 and P[1] == k * P[0], "P on DE and CM")
# the lines G1S, G2T, G3R, without fractions, for every k = uvw
s = 1 + p * q * r
L1 = p * k * (1 - q) * c - (k - r) * b
L2 = q * (k - r) * a - (1 - p) * c
L3 = r * (1 - p) * b - (1 - q) * a
need(s * L1 == p * r * (1 - q) * c1 - (k - r) * b1, "L1 passes through S")
need(s * L2 == p * q * (k - r) * a1 - (1 - p) * c1, "L2 passes through T")
need(s * L3 == q * r * (1 - p) * b1 - (1 - q) * a1, "L3 passes through R")


def one(f):
    """Put k = 1."""
    t = {}
    for e, d in f.t.items():
        g = e[:3] + (0,) + e[4:]
        t[g] = t.get(g, 0) + d
    return Poly(t)


W = r * (1 - p) * X + p * (1 - q) * Y + q * (1 - r) * Z
d = 1 - p * q * r
need(one(L1) == d * X - W and one(L2) == d * Y - W and one(L3) == d * Z - W, "k = 1: the key identities")
need(one(L1 - L2) == d * (X - Y), "k = 1: difference")
need(all(one(f).at((1, 1, 1)) == (1 - p) * (1 - q) * (1 - r) for f in (L1, L2, L3)), "k = 1: value at H")
V1, V2, V3 = (1 - q + q * r, r, r), (p, 1 - r + r * p, p), (q, q, 1 - p + p * q)
need(all(f.at(V) == 0 for f, V in ((one(L2), V1), (one(L3), V1), (one(L1), V2), (one(L3), V2), (one(L1), V3), (one(L2), V3))), "k = 1: vertices")
# the converse: the points of L1, L2, L3 on the three cevians, for every k; t is the free coordinate, here called X
need(L1.at((1, k, X)) == (1 - q) * p * k * (r - k) - (k - r) * (q * X - 1), "L1 on CM")
need(L2.at((1, k, X)) == q * (k - r) * (p * k - X) - (1 - p) * (r - k), "L2 on CM")
need(L1.at((1, X, 1)) == p * k * (1 - q) * (r - X) + (k - r) * (1 - q), "L1 on BL")
need(L3.at((1, X, 1)) == -r * (1 - p) * (1 - q) - (1 - q) * (p * X - 1), "L3 on BL")
need(L2.at((X, 1, 1)) == -q * (k - r) * (1 - p) - (1 - p) * (r * X - 1), "L2 on AK")
need(L3.at((X, 1, 1)) == r * (1 - p) * (q - X) + (1 - q) * (1 - p), "L3 on AK")
print("1. All identities of PROOF.md hold as identities between polynomials")


# ---------- Part 2: the configuration in ordinary coordinates, with the names of the paper ----------
def cr(u, v):
    """Line through two points, or common point of two lines; (0, 0, 0) if they coincide."""
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot(u, v):
    return sum(i * j for i, j in zip(u, v))


ZERO = (0, 0, 0)


def configuration(corners, d123, uvw):
    A, B, C = [(F(x), F(y), F(1)) for x, y in corners]

    def cut(U, V, t):                               # the point between U and V with |U point| / |point V| = t
        return tuple((x + t * y) / (1 + t) for x, y in zip(U, V))
    g = {"A": A, "B": B, "C": C}
    g["D"], g["E"], g["F"] = cut(B, C, d123[0]), cut(C, A, d123[1]), cut(A, B, d123[2])
    g["K"], g["L"], g["M"] = cut(B, C, uvw[0]), cut(C, A, uvw[1]), cut(A, B, uvw[2])

    def line(two):
        i = 2 if two[1:2].isdigit() else 1
        return cr(g[two[:i]], g[two[i:]])
    for name, l1, l2 in (("N", "AK", "EF"), ("Q", "BL", "DF"), ("P", "CM", "DE"), ("R", "DN", "EQ"), ("S", "FP", "EQ"),
                         ("T", "FP", "DN"), ("G1", "BE", "CF"), ("G2", "AD", "CF"), ("G3", "AD", "BE")):
        g[name] = cr(line(l1), line(l2))
    lines = [line(z) for z in ("G1S", "G2T", "G3R")]
    return g, lines, [line(z) for z in ("AK", "BL", "CM")]


def report(lines, cevians):
    """Which vertices lie on their cevian (G2T.G3R on AK, G1S.G3R on BL, G1S.G2T on CM), and is there a triangle?"""
    (x, y, z), (ak, bl, cm) = lines, cevians
    return [dot(cr(y, z), ak) == 0, dot(cr(x, z), bl) == 0, dot(cr(x, y), cm) == 0], dot(x, cr(y, z)) != 0


rnd = random.Random(2026)


def ratio():
    return F(rnd.randint(1, 12), rnd.randint(1, 12))


def corners():
    while True:
        T = [(rnd.randint(-9, 9), rnd.randint(-9, 9)) for _ in range(3)]
        if (T[1][0] - T[0][0]) * (T[2][1] - T[0][1]) != (T[1][1] - T[0][1]) * (T[2][0] - T[0][0]):
            return T


count = [0, 0, 0]
while count[0] < 2000 or count[1] < 2000:
    d123, u, v, w = [ratio() for _ in range(3)], ratio(), ratio(), ratio()
    if count[0] < 2000:
        w0 = 1 / (u * v)
    else:
        w0 = w
        if u * v * w == 1:
            continue
    if d123[0] == u or d123[1] == v or d123[2] == w0:
        continue
    g, lines, cev = configuration(corners(), d123, (u, v, w0))
    need(ZERO not in lines and ZERO not in g.values(), "everything is defined")
    on, tri = report(lines, cev)
    if count[0] < 2000:
        product = d123[0] * d123[1] * d123[2]
        need(all(on) and tri == (product != 1), "uvw = 1: vertices on AK, BL, CM")
        if tri:
            count[0] += 1
    else:
        need(not any(on), "uvw != 1: no vertex on its cevian")
        need(all(cr(lines[i], lines[j]) != ZERO for i, j in ((0, 1), (0, 2), (1, 2))), "uvw != 1: three different lines")
        count[1] += 1
print("2. uvw = 1:  %d random configurations, all three vertices on AK, BL, CM in every one" % count[0])
print("   uvw != 1: %d random configurations, no vertex on its line in any of them" % count[1])

# ---------- Part 3: the special cases, with uvw = 1 ----------
for _ in range(200):
    T, u, v, d1, d2 = corners(), ratio(), ratio(), ratio(), ratio()
    w = 1 / (u * v)
    if d1 != u and d2 != v and 1 / (d1 * d2) != w:                  # delta1 delta2 delta3 = 1
        g, lines, cev = configuration(T, (d1, d2, 1 / (d1 * d2)), (u, v, w))
        need(ZERO not in lines and all(cr(lines[0], z) == ZERO for z in lines), "product 1: the three lines coincide")
    d3 = ratio()
    if d2 != v and d3 != w:                                         # D = K
        g, lines, cev = configuration(T, (u, d2, d3), (u, v, w))
        H = cr(cev[0], cev[1])
        need(ZERO not in lines and cr(lines[1], cev[0]) == ZERO == cr(lines[2], cev[0]) and dot(lines[0], H) == 0, "D = K")
    if d3 != w:                                                     # D = K and E = L
        need(configuration(T, (u, v, d3), (u, v, w))[1][2] == ZERO, "D = K and E = L: G3 = R")
g, lines, cev = configuration(((0, 1), (0, 0), (1, 0)), (F(2), F(1, 4), F(3)), (F(1), F(1), F(1)))
on, tri = report(lines, cev)
V = cr(lines[0], lines[1])
need(all(on) and tri and V[2] == 0 and V != ZERO and lines[0][:2] != (0, 0), "a vertex at infinity")
print("3. The special cases (product 1, D = K, D = K and E = L, a vertex at infinity) are as described")

# ---------- Part 4: the example ----------
g, lines, cev = configuration(((0, 1), (0, 0), (1, 0)), (F(2), F(2), F(3)), (F(1), F(1), F(1)))
flat = {n: (z[0] / z[2], z[1] / z[2]) for n, z in g.items()}
flat["H"] = tuple(t / cr(cev[0], cev[1])[2] for t in cr(cev[0], cev[1])[:2])
for n, (y, z) in (("G2T.G3R", (1, 2)), ("G1S.G3R", (0, 2)), ("G1S.G2T", (0, 1))):
    t = cr(lines[y], lines[z])
    flat[n] = (t[0] / t[2], t[1] / t[2])
print("4. Example: A = (0,1), B = (0,0), C = (1,0), ratios 2, 2, 3 and 1, 1, 1")
for n in ("D", "E", "F", "K", "L", "M", "H", "N", "Q", "P", "R", "S", "T", "G1", "G2", "G3", "G2T.G3R", "G1S.G3R", "G1S.G2T"):
    print("   %-8s (%s, %s)" % (n, *flat[n]))
expected = {"D": "2/3 0", "E": "1/3 2/3", "F": "0 1/4", "N": "3/13 7/13", "Q": "2/11 2/11", "P": "5/9 2/9", "G1": "1/9 2/9", "S": "1/5 6/25",
            "G2": "3/5 1/10", "T": "15/31 7/31", "G3": "2/7 4/7", "R": "8/29 14/29", "G2T.G3R": "3/11 5/11", "G1S.G3R": "1/4 1/4", "G1S.G2T": "3/7 2/7"}
need(all(flat[n] == tuple(F(t) for t in z.split()) for n, z in expected.items()), "the numbers in README.md")


def slope(m, n):
    return (flat[n][1] - flat[m][1]) / (flat[n][0] - flat[m][0])


need(slope("G1", "S") == slope("G1", "G1S.G3R") == slope("G1", "G1S.G2T") == F(1, 5), "slope of G1S")
need(slope("G2", "T") == slope("G2", "G2T.G3R") == slope("G2", "G1S.G2T") == F(-13, 12), "slope of G2T")
need(slope("G3", "R") == slope("G3", "G2T.G3R") == slope("G3", "G1S.G3R") == 9, "slope of G3R")
print("ALL TESTS PASS")

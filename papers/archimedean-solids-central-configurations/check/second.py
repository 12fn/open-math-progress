"""Theorem 1, second program. It shares no code with exact.py and was written separately.

Differences: each solid is the orbit of one point under a group of matrices that is generated here; the numbers live in Q[x]/(f) with one
generator x (degree 1, 2, 3 or 6); the faces at the vertex p are found exactly; and for the four solids whose vertices are not on a
mirror another direction u is used.

For each solid: 1. the orbit has the right size, and the faces at p, in cyclic order, are regular polygons with the right numbers of
corners and with equal edges; 2. the kernel S is not 0 and has one sign between the least and the greatest squared distance with c_D != 0.
The cuboctahedron and the icosidodecahedron are included: there the sideways pull vanishes at every distance."""
from fractions import Fraction as F
from math import floor, ceil


class Field:
    "Q[x]/(f), f monic, coefficients from low to high, and one real root of f between lo and hi"

    def __init__(self, f, lo, hi):
        self.f, self.n = [F(a) for a in f], len(f) - 1
        lo, hi = F(lo), F(hi)
        up = self.at(hi) > 0
        assert (self.at(lo) > 0) != up
        for step in range(400):
            mid = (lo + hi) / 2
            lo, hi = (lo, mid) if (self.at(mid) > 0) == up else (mid, hi)
        lo, hi = F(floor(lo * 2**420), 2**420), F(ceil(hi * 2**420), 2**420)
        self.powers = [(F(1), F(1))]
        for _ in range(1, self.n):
            a, b = self.powers[-1]
            self.powers.append((a * lo, b * hi))            # the roots used here are positive

    def at(self, x):
        return sum(c * x**i for i, c in enumerate(self.f))

    def __call__(self, *a):
        return El(self, [F(c) for c in a] + [F(0)] * (self.n - len(a)))


class El:
    __slots__ = ("K", "c")

    def __init__(self, K, c):
        self.K, self.c = K, tuple(c)

    def of(self, o):
        return o if isinstance(o, El) else self.K(o)

    def __add__(self, o):
        return El(self.K, [a + b for a, b in zip(self.c, self.of(o).c)])

    __radd__ = __add__

    def __neg__(self):
        return El(self.K, [-a for a in self.c])

    def __sub__(self, o):
        return self + (-self.of(o))

    def __mul__(self, o):
        if not isinstance(o, El):
            return El(self.K, [a * o for a in self.c])
        n, f = self.K.n, self.K.f
        r = [F(0)] * (2 * n - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    r[i + j] += a * b
        for i in range(2 * n - 2, n - 1, -1):
            if r[i]:
                for j in range(n):
                    r[i - n + j] -= r[i] * f[j]
        return El(self.K, r[:n])

    __rmul__ = __mul__

    def __eq__(self, o):
        return self.c == self.of(o).c

    def __hash__(self):
        return hash(self.c)

    def sign(self):
        if not any(self.c):
            return 0
        lo = hi = F(0)
        for a, (l, h) in zip(self.c, self.K.powers):
            lo, hi = (lo + a * l, hi + a * h) if a > 0 else (lo + a * h, hi + a * l)
        assert lo > 0 or hi < 0, "sign not decided"
        return 1 if lo > 0 else -1

    def __float__(self):
        return float(sum(a * l for a, (l, _) in zip(self.c, self.K.powers)))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def orbit(matrices, p):
    seen, todo = {p}, [p]
    while todo:
        q = todo.pop()
        for g in matrices:
            r = tuple(dot(row, q) for row in g)
            if r not in seen:
                seen.add(r)
                todo.append(r)
    return list(seen)


def groups(K, phi=None):
    o, z = K(1), K(0)
    cycle = ((z, o, z), (z, z, o), (o, z, z))
    half = ((o, z, z), (z, -o, z), (z, z, -o))
    quarter = ((z, -o, z), (o, z, z), (z, z, o))
    swap = ((z, o, z), (o, z, z), (z, z, o))
    central = ((-o, z, z), (z, -o, z), (z, z, -o))
    G = {"Td": [cycle, half, swap], "O": [cycle, quarter], "Oh": [cycle, quarter, central]}
    if phi is not None:
        a, b, h = (phi - 1) * F(1, 2), phi * F(1, 2), K(F(1, 2))
        fifth = ((a, b, -h), (-b, h, a), (h, a, b))         # rotation by 72 degrees about (0, 1, phi)
        assert all(dot(fifth[i], fifth[j]) == (1 if i == j else 0) for i in range(3) for j in range(3))
        G["I"], G["Ih"] = [cycle, half, fifth], [cycle, half, fifth, central]
    return G


Q1 = Field([-1, 1], F(1, 2), 2)
Q2 = Field([-2, 0, 1], 1, 2)
Q3 = Field([-1, -1, -1, 1], 1, 2)
Q5 = Field([-1, -1, 1], 1, 2)
Q6 = Field([1, 0, -6, -3, 4, 4, 1], F(7, 10), 1)            # x^3 + 2 x^2 = phi^2 with phi = x^3 + 2 x^2 - 1
r2, t, phi, x = Q2(0, 1), Q3(0, 1), Q5(0, 1), Q6(0, 1)
phi6 = x * x * x + 2 * x * x - 1
assert phi6 * phi6 == phi6 + 1 and phi * phi == phi + 1
o1, o2, o5 = Q1(1), Q2(1), Q5(1)
g1, g2, g3, g5, g6 = groups(Q1), groups(Q2), groups(Q3), groups(Q5, phi), groups(Q6, phi6)
f2 = phi6 * phi6
# name: group, point p, m, vertices, corners of the faces around a vertex, direction u
SOLIDS = {
    "truncated tetrahedron": (g1["Td"], (o1, o1, 3 * o1), 2, 12, "3.6.6", (0, 0, 1)),
    "truncated cube": (g2["Oh"], (r2 - 1, o2, o2), 3, 24, "3.8.8", (0, 0, 1)),
    "truncated octahedron": (g1["Oh"], (0 * o1, o1, 2 * o1), 3, 24, "4.6.6", (0, 0, 1)),
    "rhombicuboctahedron": (g2["Oh"], (o2, o2, 1 + r2), 3, 24, "3.4.4.4", (0, 2, -1)),
    "truncated cuboctahedron": (g2["Oh"], (o2, 1 + r2, 1 + 2 * r2), 3, 48, "4.6.8", (0, 2, -3)),
    "snub cube": (g3["O"], (Q3(1), t * t - t - 1, t), 3, 24, "3.3.3.3.4", (0, 1, -2)),
    "truncated dodecahedron": (g5["Ih"], (phi - 1, 0 * o5, 2 + phi), 5, 60, "3.10.10", (2, -3, -1)),
    "truncated icosahedron": (g5["Ih"], (0 * o5, o5, 3 * phi), 5, 60, "5.6.6", (0, 0, 1)),
    "rhombicosidodecahedron": (g5["Ih"], (o5, o5, phi * phi * phi), 5, 60, "3.4.5.4", (1, 0, 2)),
    "truncated icosidodecahedron": (g5["Ih"], (phi - 1, phi - 1, 3 + phi), 5, 120, "4.6.10", (1, 1, -2)),
    "snub dodecahedron": (g6["I"], (f2 - f2 * x, -(f2 * phi6) + phi6 * x + 2 * phi6 * x * x, x), 5, 60, "3.3.3.3.5", (0, 1, 3)),
    "cuboctahedron": (g2["Oh"], (o2, o2, 0 * o2), None, 12, "3.4.3.4", None),
    "icosidodecahedron": (g5["Ih"], (0 * o5, 0 * o5, 2 * o5), None, 30, "3.5.3.5", None),
}


def faces(V, p, near):
    """The faces at p, as numbers of corners in cyclic order. For two nearest neighbours a, b of p the plane p, a, b carries a face if all
    vertices are on one side. If the faces found this way form one closed cycle through all the nearest neighbours, they are all faces at p,
    and all edges at p are shortest distances. All vertices are equivalent, so all edges are equal. A face has its corners on a circle, so it is regular."""
    link = {a: [] for a in near}
    for i, a in enumerate(near):
        for b in near[:i]:
            n = cross(minus(a, p), minus(b, p))
            side = [dot(n, minus(q, p)).sign() for q in V]
            if min(side) >= 0 or max(side) <= 0:
                link[a].append((b, side.count(0)))
                link[b].append((a, side.count(0)))
    assert all(len(z) == 2 for z in link.values()), "faces"
    a, cycle, last = near[0], [], None
    while True:
        b, k = link[a][0] if link[a][0][0] != last else link[a][1]
        cycle.append(k)
        a, last = b, a
        if a == near[0]:
            break
    assert len(cycle) == len(near), "faces"
    turns = [z[i:] + z[:i] for z in (cycle, cycle[::-1]) for i in range(len(cycle))]
    return ".".join(map(str, min(turns)))


def run(name):
    matrices, p, m, N, face, u = SOLIDS[name]
    V = orbit(matrices, p)
    assert len(V) == N
    norm = dot(p, p)
    shells = {}
    for q in V:
        if q != p:
            w = minus(q, p)
            shells.setdefault(dot(w, w), []).append(q)
    D = sorted(shells, key=float)
    for a, b in zip(D, D[1:]):
        assert (b - a).sign() == 1
    assert faces(V, p, shells[D[0]]) == face
    side = []                                                # |p|^2 times the sideways part of the sum of each shell
    for d in D:
        s = tuple(sum((q[i] for q in shells[d]), 0 * p[0]) for i in range(3))
        k = dot(s, p)
        side.append(tuple(norm * a - k * b for a, b in zip(s, p)))
    if m is None:
        assert not any(a.sign() for v in side for a in v)
        return f"{name}: {N} vertices, faces {face}; no sideways pull at any distance"
    for k in range(m):                                       # vanishing moments in every direction
        for i in range(3):
            s = 0 * p[0]
            for d, v in zip(D, side):
                z = v[i]
                for _ in range(k):
                    z = z * d
                s = s + z
            assert s == 0, "moment"
    c = [dot(v, tuple(p[0].K(a) for a in u)) for v in side]
    used = [i for i, z in enumerate(c) if z.sign()]
    pieces = []
    for i in range(used[0], used[-1]):
        signs = []
        for k in range(m):
            s = 0 * p[0]
            for j in range(used[0], i + 1):
                z = c[j]
                for factor in [D[i] - D[j]] * (m - 1 - k) + [D[i + 1] - D[j]] * k:
                    z = z * factor
                s = s + z
            signs.append(s.sign())
        assert i == used[0] or signs[0] != 0, "kernel"        # the value at D[i]
        pieces.append(set(signs) - {0})
    assert pieces[0] in ({1}, {-1}) and all(z == pieces[0] for z in pieces), "kernel"
    ends = used[0] == 0 and used[-1] == len(D) - (2 if tuple(-a for a in p) in V else 1)
    assert ends
    return f"{name}: {N} vertices, faces {face}; {len(D)} distances, m = {m}, u = {u}: the kernel has one sign"


if __name__ == "__main__":
    for name in SOLIDS:
        print(run(name), flush=True)
    assert len(SOLIDS) == 13
    print("second.py: all 13 solids checked")

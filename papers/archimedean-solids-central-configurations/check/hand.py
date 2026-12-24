"""The hand computations of Section 3 of the paper, repeated exactly, and the pocket-calculator example of the README.
Numbers x + y sqrt(2) with rational x, y. This file uses no other file of the repository."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import atan2, degrees, sqrt


class R:
    "x + y sqrt(2)"

    def __init__(self, x, y=0):
        self.x, self.y = Q(x), Q(y)

    def __add__(self, o):
        o = o if isinstance(o, R) else R(o)
        return R(self.x + o.x, self.y + o.y)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, R) else R(o)
        return R(self.x * o.x + 2 * self.y * o.y, self.x * o.y + self.y * o.x)

    __rmul__ = __mul__

    def __neg__(self):
        return R(-self.x, -self.y)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, R) else R(o)))

    def __eq__(self, o):
        o = o if isinstance(o, R) else R(o)
        return self.x == o.x and self.y == o.y

    def __hash__(self):
        return hash((self.x, self.y))

    def sign(self):
        "x + y sqrt(2) and x have the same sign if x^2 > 2 y^2, otherwise it has the sign of y"
        z = self.x if self.x**2 > 2 * self.y**2 else self.y
        return (z > 0) - (z < 0)

    def __repr__(self):
        return f"{self.x}{'+' if self.y >= 0 else '-'}{abs(self.y)}r" if self.y else str(self.x)


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2]


def vertices(p):
    return {tuple(s[i] * p[w[i]] for i in range(3)) for w in permutations(range(3)) for s in product((1, -1), repeat=3)}


def shell_sums(p, e):
    "E(s) = sum of q.e over the vertices q with p.q = s, without p and -p"
    assert dot(p, e) == 0
    E = {}
    for q in vertices(p):
        s = dot(p, q)
        if s not in (dot(p, p), -dot(p, p)):
            E[s] = E.get(s, R(0)) + dot(q, e)
    return E


def changes(values):
    s = [v.sign() for v in values if v.sign()]
    return sum(1 for a, b in zip(s, s[1:]) if a != b)


r = R(0, 1)
one, zero = R(1), R(0)

# truncated octahedron, truncated cube, rhombicuboctahedron: the tables of E(s) for s > 0, in the order of increasing distance
tables = {
    "truncated octahedron": ((zero, one, R(2)), (zero, R(2), -one), [(4, -1), (3, -4), (2, 6), (1, 4)], 3),
    "truncated cube": ((r - 1, one, one), (R(2), one - r, one - r), [(2 * r - 1, R(4, -2)), (one, R(4, -4)), (R(3, -2), R(0, -2))], 3),
    "rhombicuboctahedron": ((r + 1, one, one), (R(2), -one - r, -one - r), [(R(3, 2), R(0, -2)), (R(1, 2), R(4, 2)), (one, R(-4, -4))], 5),
}
for name, (p, e, table, count) in tables.items():
    E = shell_sums(p, e)
    want = {}
    for s, v in table:
        s, v = (z if isinstance(z, R) else R(z) for z in (s, v))
        want[s], want[-s] = v, -v
    want.setdefault(zero, zero)
    E.setdefault(zero, zero)
    assert E == want, (name, E)
    assert sum((s * v for s, v in E.items()), zero) == 0
    order = [want[s if isinstance(s, R) else R(s)] for s, _ in table]
    order += [-v for v in reversed(order)]
    assert changes(order) == count
    print(f"{name}: E = {order[:len(order) // 2]}, first moment 0, {count} sign changes")

# rhombicuboctahedron: S(Z) = sum of E(s) (Z + s)^2 over s > -Z, as polynomials (constant, linear, quadratic coefficient)
E1, E2, E3 = R(0, -2), R(4, 2), R(-4, -4)
s1, s2, s3 = R(3, 2), R(1, 2), one


def square(E, s):
    return [E * s * s, 2 * E * s, E]


second = [a + b for a, b in zip(square(E1, s1), square(E2, s2))]
third = [a + b for a, b in zip(second, square(E3, s3))]
assert second == [R(4), R(8, 8), R(4)] and third == [R(0, -4), R(0), R(0, -4)]
for z in (-s2, -s3):
    assert second[0] + second[1] * z + second[2] * z * z == R(0, -8)
print("rhombicuboctahedron: S = 4Z^2 + 8(1+r)Z + 4 with value -8r at both ends, then -4r(Z^2+1); r = sqrt(2)")

# truncated tetrahedron, in integers
p, e = (3, 1, 1), (2, -3, -3)
V = [tuple(s[i] * p[w[i]] for i in range(3)) for w in ((0, 1, 2), (1, 0, 2), (1, 2, 0)) for s in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
assert len(set(V)) == 12 and p in V
c, n = {}, {}
for q in V:
    if q != p:
        d = sum((a - b)**2 for a, b in zip(p, q))
        c[d] = c.get(d, 0) - dot(q, e)
        n[d] = n.get(d, 0) + 1
assert c == {8: 8, 24: -12, 32: -8, 40: 12} and n == {8: 3, 24: 4, 32: 2, 40: 2}
S = [sum(z * max(y - d, 0) for d, z in c.items()) for y in (8, 24, 32, 40)]
assert S == [0, 128, 96, 0]
assert [sum(z * d**k for d, z in c.items()) for k in (0, 1, 2)] == [0, 0, 4608]
print("truncated tetrahedron: c = 8, -12, -8, 12 at D = 8, 24, 32, 40; S = 0, 128, 96, 0; sums for r^2, r^4, r^6: 0, 0, 4608")
parts = [z / d**1.5 for d, z in sorted(c.items())]
print("  gravity:", " ".join(f"{z:+.5f}" for z in parts), f"= {sum(parts):.5f}")
side = sum(parts) / sqrt(dot(e, e))
inward = sum(n[d] / sqrt(d) for d in n) / 2 / sqrt(dot(p, p))
print(f"  sideways {side:.5f}, towards the centre {inward:.5f}, angle {degrees(atan2(side, inward)):.2f} degrees")
assert side > 0.05
print("hand.py: all hand computations agree")

"""Theorem 1, first program: exact check for the eleven Archimedean solids that are not central for gravity.

For each solid: the vertices, one vertex p and a direction u (Table 1 of the paper). With e = |p|^2 u - (p.u) p let
    c_D = sum of (p - q).e over the vertices q at squared distance D from p.
The program checks, without rounding,
 1. for k = 0, ..., m-1 the sum of D^k (q - p) over all vertices q is a multiple of p (the forces r^2, ..., r^(2m) are radial),
 2. S(y) = sum of c_D (y - D)^(m-1) over D < y is positive for all y between the least and the greatest D with c_D != 0,
 3. this greatest D is the greatest squared distance from p, or the last one before the opposite vertex -p if -p is a vertex.
For 2 it computes the Bernstein coefficients of S between neighbouring D: all must be >= 0, one of them > 0, and the values at the D inside
the interval > 0.

Numbers are polynomials in a (a^2 = c1 a + c0) and x (a cubic) with fractions as coefficients. If all coefficients are 0, the number is 0.
Otherwise its sign comes from rational bounds for a and x that are less than 2^-270 apart, and the program stops if they do not decide it."""
from fractions import Fraction as Q
from itertools import permutations, product


def bisect(f, lo, hi, steps=320):
    lo, hi = Q(lo), Q(hi)
    assert f(lo) < 0 < f(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) <= 0 else (lo, mid)
    return lo, hi


def interval_mul(A, B):
    e = [p * q for p in A for q in B]
    return min(e), max(e)


class Field:
    """a^2 = c1 a + c0 with a > 0, and x^3 = r[0] + r[1] x + r[2] x^2 with r[j] = (rational, coefficient of a), or no x."""

    def __init__(self, c0=0, c1=0, a=None, cubic=None, x=None):
        self.c0, self.c1, self.cubic, self.n = Q(c0), Q(c1), cubic, 3 if cubic else 1
        self.a = bisect(lambda t: t * t - self.c1 * t - self.c0, *a) if a else (Q(0), Q(0))
        self.x = (Q(0), Q(0))
        if cubic:
            def f(t, a_):
                return t**3 - sum((Q(r[0]) + r[1] * a_) * t**j for j, r in enumerate(cubic))
            lo, hi = bisect(lambda t: f(t, self.a[0]), *x)
            lo, hi = lo - Q(1, 2**280), hi + Q(1, 2**280)
            assert max(f(lo, a_) for a_ in self.a) < 0 < min(f(hi, a_) for a_ in self.a)
            self.x = (lo, hi)

    def __call__(self, *v):
        "v[j] is the coefficient of x^j: a rational number, or a pair (rational, coefficient of a)"
        w = [Q(0)] * (2 * self.n)
        for j, c in enumerate(v):
            w[2 * j], w[2 * j + 1] = map(Q, c if isinstance(c, tuple) else (c, 0))
        return Number(self, tuple(w))


class Number:
    __slots__ = "F", "v"

    def __init__(self, F, v):
        self.F, self.v = F, v

    def lift(self, o):
        return o if isinstance(o, Number) else self.F(o)

    def __add__(self, o):
        return Number(self.F, tuple(p + q for p, q in zip(self.v, self.lift(o).v)))

    __radd__ = __add__

    def __neg__(self):
        return Number(self.F, tuple(-p for p in self.v))

    def __sub__(self, o):
        return self + (-self.lift(o))

    def __rsub__(self, o):
        return self.lift(o) - self

    def __mul__(self, o):
        if not isinstance(o, Number):
            return Number(self.F, tuple(p * o for p in self.v))
        F, n = self.F, self.F.n

        def mul(p, q):
            t = p[1] * q[1]
            return p[0] * q[0] + t * F.c0, p[0] * q[1] + p[1] * q[0] + t * F.c1

        R = [[Q(0), Q(0)] for _ in range(2 * n - 1)]
        for i in range(n):
            for j in range(n):
                z = mul(self.v[2 * i:2 * i + 2], o.v[2 * j:2 * j + 2])
                R[i + j][0] += z[0]
                R[i + j][1] += z[1]
        for d in range(2 * n - 2, n - 1, -1):
            for j in range(3):
                z = mul(R[d], F.cubic[j])
                R[d - 3 + j][0] += z[0]
                R[d - 3 + j][1] += z[1]
        return Number(F, tuple(t for w in R[:n] for t in w))

    __rmul__ = __mul__

    def __pow__(self, k):
        r = self.F(1)
        for _ in range(k):
            r = r * self
        return r

    def __eq__(self, o):
        return self.v == self.lift(o).v

    def __hash__(self):
        return hash(self.v)

    def bounds(self):
        r = (Q(0), Q(0))
        for j in range(self.F.n - 1, -1, -1):
            c = interval_mul(self.F.a, (self.v[2 * j + 1],) * 2)
            r = interval_mul(r, self.F.x)
            r = (r[0] + c[0] + self.v[2 * j], r[1] + c[1] + self.v[2 * j])
        return r

    def sign(self):
        if not any(self.v):
            return 0
        lo, hi = self.bounds()
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        raise ArithmeticError("sign not decided")

    def __float__(self):
        return float(self.bounds()[0])


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1] + p[2] * q[2]


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def odd(p):
    return sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3)) % 2


def images(v, rule=lambda parity, minus: True):
    "Signed permutations of v. rule(parity of the permutation, parity of the number of minus signs) selects some of them."
    out = set()
    for p in permutations(range(3)):
        for s in product((1, -1), repeat=3):
            if rule(odd(p), sum(z < 0 for z in s) % 2):
                out.add(tuple(v[p[i]] * s[i] for i in range(3)))
    return out


RAT, SQRT2, GOLDEN = Field(), Field(2, 0, (1, 2)), Field(1, 1, (1, 2))
TRIB = Field(cubic=((1, 0), (1, 0), (1, 0)), x=(1, 2))                                   # t^3 = t^2 + t + 1
SNUB = Field(1, 1, (1, 2), cubic=((1, 1), (0, 0), (-2, 0)), x=(Q(1, 2), 1))              # x^3 + 2 x^2 = phi^2


def point(F, *c):
    return tuple(F(z) for z in c)


def icosahedral(*vs):
    "Even permutations and all signs. The last lines check that (0, 1, phi) is on a five-fold axis."
    out = set()
    for v in vs:
        out |= images(point(GOLDEN, *v), lambda parity, minus: parity == 0)
    a, b, h = point(GOLDEN, (Q(-1, 2), Q(1, 2)), (0, Q(1, 2)), Q(1, 2))
    fifth = ((a, b, -h), (-b, h, a), (h, a, b))            # rotation by 72 degrees about (0, 1, phi)
    assert {tuple(dot(w, q) for w in fifth) for q in out} == out, "position"
    return out, point(GOLDEN, *vs[0])


def snub_dodecahedron():
    F = SNUB
    f, x, one, zero, half = F((0, 1)), F(0, 1), F(1), F(0), Q(1, 2)
    seed = (f**2 - f**2 * x, -f**3 + f * x + 2 * f * x**2, x)
    n = (one * half, (f - 1) * half, f * half)             # a two-fold axis, |n| = 1
    assert dot(n, n) == 1
    cycle = [[zero, one, zero], [zero, zero, one], [one, zero, zero]]
    half1 = [[-one, zero, zero], [zero, -one, zero], [zero, zero, one]]
    half2 = [[n[i] * n[j] * 2 - (1 if i == j else 0) for j in range(3)] for i in range(3)]
    group = [[[one, zero, zero], [zero, one, zero], [zero, zero, one]]]
    seen = {tuple(z for w in group[0] for z in w)}
    for g in group:
        for h in (cycle, half1, half2):
            k = [[h[i][0] * g[0][j] + h[i][1] * g[1][j] + h[i][2] * g[2][j] for j in range(3)] for i in range(3)]
            key = tuple(z for w in k for z in w)
            if key not in seen:
                seen.add(key)
                group.append(k)
                assert len(group) <= 60
    assert len(group) == 60
    return {tuple(dot(w, seed) for w in g) for g in group}, seed


def solids():
    "name, number of vertices, edges at a vertex, m, vertices, p, u"
    p = point(RAT, 3, 1, 1)
    yield "truncated tetrahedron", 12, 3, 2, images(p, lambda parity, minus: minus == 0), p, (1, 0, 0)
    p = point(SQRT2, (-1, 1), 1, 1)
    yield "truncated cube", 24, 3, 3, images(p), p, (-1, 0, 0)
    p = point(RAT, 0, 1, 2)
    yield "truncated octahedron", 24, 3, 3, images(p), p, (0, 1, -1)
    p = point(SQRT2, 1, 1, (1, 1))
    yield "rhombicuboctahedron", 24, 4, 3, images(p), p, (0, 0, 1)
    p = point(SQRT2, 1, (1, 1), (1, 2))
    yield "truncated cuboctahedron", 48, 3, 3, images(p), p, (0, -1, 1)
    t = TRIB(0, 1)
    s = t * t - t - 1
    assert t * s == 1
    p = (TRIB(1), s, t)
    yield "snub cube", 24, 5, 3, images(p, lambda parity, minus: parity == minus), p, (-1, -2, 1)
    V, p = icosahedral(((-1, 1), 0, (2, 1)), ((0, 1), (-1, 1), (0, 2)), (2, (0, 1), (1, 1)))
    yield "truncated dodecahedron", 60, 3, 5, V, p, (-1, 0, 0)
    V, p = icosahedral((0, 1, (0, 3)), (1, (2, 1), (0, 2)), ((0, 1), 2, (1, 2)))
    yield "truncated icosahedron", 60, 3, 5, V, p, (0, -1, 0)
    V, p = icosahedral((1, 1, (1, 2)), ((0, 1), (1, 1), (0, 2)), (0, (2, 1), (1, 1)))
    yield "rhombicosidodecahedron", 60, 4, 5, V, p, (0, 0, -1)
    V, p = icosahedral(((-1, 1), (-1, 1), (3, 1)), ((0, 1), (-2, 2), (1, 2)), ((1, 1), (-1, 1), (-1, 3)), (2, (-1, 2), (2, 1)), (3, (0, 1), (0, 2)))
    yield "truncated icosidodecahedron", 120, 3, 5, V, p, (0, 1, 0)
    V, p = snub_dodecahedron()
    yield "snub dodecahedron", 60, 5, 5, V, p, (-2, 1, 0)


def check(N, edges, m, V, p, u):
    norm = dot(p, p)
    assert len(V) == N and p in V and all(dot(q, q) == norm for q in V)
    others = [(q, sub(p, q)) for q in V if q != p]
    others = [(q, w, dot(w, w)) for q, w in others]

    # 1. vanishing moments in every direction
    for k in range(m):
        M = [sum((w[i] * D**k for _, w, D in others), 0 * p[0]) for i in range(3)]
        assert all(M[i] * p[j] == M[j] * p[i] for i in range(3) for j in range(3)), "moment"

    # the numbers c_D
    e = tuple(norm * u[i] - dot(p, u) * p[i] for i in range(3))
    assert dot(e, p) == 0
    c = {}
    for _, w, D in others:
        c[D] = c.get(D, 0) + dot(w, e)
    D = sorted(c, key=float)
    assert all((b - a).sign() == 1 for a, b in zip(D, D[1:]))
    assert sum(1 for z in others if z[2] == D[0]) == edges
    c = [c[d] for d in D]
    assert all(sum((z * d**k for z, d in zip(c, D)), 0 * p[0]) == 0 for k in range(m))

    # 3. the interval
    used = [i for i, z in enumerate(c) if z.sign() != 0]
    opposite = tuple(-z for z in p) in V
    assert used[0] == 0 and used[-1] == len(D) - (2 if opposite else 1)

    # 2. S > 0 inside
    for i in range(used[-1]):
        a, b, signs = D[i], D[i + 1], []
        for k in range(m):       # coefficient number k of the piece on [a, b]
            signs.append(sum((c[j] * (a - D[j])**(m - 1 - k) * (b - D[j])**k for j in range(i + 1)), 0 * a).sign())
        assert min(signs) >= 0 and max(signs) == 1, "S is not positive"
        assert i == 0 or signs[0] == 1, "S is not positive"          # the value S(a), a = D[i]
    return len(D), opposite


if __name__ == "__main__":
    count = 0
    for name, N, edges, m, V, p, u in solids():
        n, opposite = check(N, edges, m, V, p, u)
        count += 1
        print(f"{name:28s}{N:4d} vertices, {edges} edges at p, {n:2d} distances{' (the last is -p)' if opposite else '':18s} m = {m}, u = {u}: moments 0..{m - 1} vanish, S > 0", flush=True)
    assert count == 11
    print("exact.py: all 11 solids checked")

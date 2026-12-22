"""Proof checker. Only standard Python and integers. Run without -O."""

import json, sys
from math import isqrt

if not __debug__:
    raise RuntimeError("assertions required")
S = 10**30
K = 8


def up(a, b=S):
    return -(-a // b)


class T:
    """Polynomial in xi plus a disk of radius r. All entries scaled by S."""

    def __init__(self, a, r=0):
        self.a = a
        self.r = r
        self.n = sum(map(abs, a))

    def fat(self, r):
        return T(self.a, self.r + r)

    def norm(self):
        return self.n + self.r

    def low(self):
        return self.a[0] + abs(self.a[0]) - self.norm()

    def __neg__(self):
        return T([-x for x in self.a], self.r)

    def __add__(self, b):
        if type(b) == int:
            return T([self.a[0] + S * b] + self.a[1:], self.r)
        a, c = self.a, b.a
        if len(a) < len(c):
            a, c = c, a
        return T([x + y for x, y in zip(a, c)] + a[len(c) :], self.r + b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + -b

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if type(b) == int:
            return T([x * b for x in self.a], self.r * abs(b))
        a, c = self.a, b.a
        if not self.norm() or not b.norm():
            return zero
        p = [0] * (len(a) + len(c) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(c):
                p[i + j] += x * y
        r = up(sum(map(abs, p[K + 1 :])) + self.r * b.norm() + self.n * b.r)
        q = p[: K + 1]
        return T([x // S for x in q], r + len(q))

    __rmul__ = __mul__

    def inv(self):
        c = self.a[0]
        m = 2 * abs(c) - self.norm()
        assert m > 0, ("inverse", c, m)
        a = [S * S // c]
        for i in range(1, K + 1):
            a.append(-sum(x * y for x, y in zip(self.a[1:], reversed(a))) // c)
        v = T(a)
        return v.fat(up((1 - self * v).norm() * S, m))

    def compose(self, x):
        assert x.norm() <= S
        y = zero
        for a in reversed(self.a):
            y = y * x + T([a])
        return y.fat(self.r)

    def diff(self, k=1):
        # on half disk, rescaled to unit disk, derivatives with respect to t
        a = self.a
        for _ in range(k):
            a = [50 * i * c for i, c in enumerate(a)][1:]
        return T(a or [0], self.r * (100 if k == 1 else 20000)).compose(T([0, S // 2]))


zero = T([0])
one = T([S])


class P:
    """Quadratic algebra even+d*odd with d*d=L."""

    def __init__(self, a, b=zero):
        self.a = a
        self.b = b

    def __neg__(self):
        return P(-self.a, -self.b)

    def __add__(self, y):
        if type(y) == int:
            return P(self.a + y, self.b)
        return P(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __sub__(self, y):
        return self + -y

    def __mul__(self, y):
        if type(y) == int:
            return P(self.a * y, self.b * y)
        return P(self.a * y.a + L * (self.b * y.b), self.a * y.b + self.b * y.a)

    __rmul__ = __mul__

    def inv(self):
        v = (self.a * self.a - L * (self.b * self.b)).inv()
        return P(v * self.a, -v * self.b)


class D:
    """Sparse first derivatives in the nine unknowns."""

    def __init__(self, v, j=None):
        self.v = v
        self.j = {} if j is None else j

    def __add__(self, y):
        if type(y) == int:
            return D(self.v + y, self.j)
        j = self.j.copy()
        for i, x in y.j.items():
            j[i] = j[i] + x if i in j else x
        return D(self.v + y.v, j)

    __radd__ = __add__

    def __neg__(self):
        return D(-self.v, {i: -x for i, x in self.j.items()})

    def __sub__(self, y):
        return self + -y

    def __mul__(self, y):
        if type(y) == int:
            return D(self.v * y, {i: x * y for i, x in self.j.items()})
        j = {i: x * y.v for i, x in self.j.items()}
        for i, x in y.j.items():
            u = self.v * x
            j[i] = j[i] + u if i in j else u
        return D(self.v * y.v, j)

    __rmul__ = __mul__

    def inv(self):
        a = self.v.inv()
        b = -(a * a)
        return D(a, {i: b * x for i, x in self.j.items()})


def system(x, t, sym, jac):
    # Representatives 0, 2, 6 suffice by reflection and parity.
    global L
    L = zero if sym else t * T([S // 100])
    s, a, y, h, b, c, e, w, m = [
        D(P(v), {i: P(one)} if jac else {}) for i, v in enumerate(x)
    ]
    d = D(P(zero, one))
    o = D(P(zero))
    u = [(s - d, o), (-s - d, o)]
    for i in (1, -1):
        for j in (1, -1):
            u.append((i * a + b * d, j * (y + i * c * d)))
    u.extend([(e * d, h), (e * d, -h)])
    g = []
    z = -m
    for i in [0, 2, 6]:
        X, Y = u[i]
        q = (1 + X * X + Y * Y).inv()
        z = z + (4 if i != 2 else 8) * q - (2 if i != 2 else 4)
        f = q * (7 + 4 * w * q)
        A, B = f * X, f * Y
        for j, (U, V) in enumerate(u):
            if j == i:
                continue
            l, r = X - U, Y - V
            k = (l * l + r * r).inv()
            A = A - k * l
            B = B - k * r
        g.extend([A, B])
    rows = [
        (g[i], k)
        for i, k in [
            (0, "a"),
            (2, "a"),
            (3, "a"),
            (5, "a"),
            (2, "b"),
            (3, "b"),
            (4, "b"),
            (0, "b"),
        ]
    ]
    if sym:
        rows[-1] = (m - D(P(T([304 * S // 100]) + t * T([S // 10]))), "a")
    rows.append((z, "a"))
    return (
        [getattr(f.v, k) for f, k in rows],
        [[getattr(f.j.get(i, P(zero)), k) for i in range(9)] for f, k in rows]
        if jac
        else None,
        -2 * g[0].v.b,
    )


def inverse(J):
    # just a preconditioner
    A = [
        [x.a[0] for x in row] + [S * int(i == j) for j in range(9)]
        for i, row in enumerate(J)
    ]
    for i in range(9):
        k = max(range(i, 9), key=lambda j: abs(A[j][i]))
        A[i], A[k] = A[k], A[i]
        A[i] = [x * S // A[i][i] for x in A[i]]
        for j in range(9):
            if i != j:
                A[j] = [x - A[j][i] * y // S for x, y in zip(A[j], A[i])]
    return [[T([x]) for x in r[9:]] for r in A]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def validate(data, i, sym, verbose=False):
    assert len(data) == 9 and all(
        len(r) == 9 and all(type(v) == int for v in r) for r in data
    )
    x = [T([v * 10**8 for v in r]) for r in data]
    t = T([(2 * i + 1) * S // 100, S // 50])
    f, _, _ = system(x, t, sym, False)
    # Pointwise Newton contraction uniform over the complex unit disk.
    radius = S // 10**8
    _, J, _ = system([v.fat(radius) for v in x], t, sym, True)
    B = inverse(J)
    Y = max(dot(row, f).norm() for row in B)
    Z = max(
        sum((dot(row, col) - int(k == j)).norm() for j, col in enumerate(zip(*J)))
        for k, row in enumerate(B)
    )
    if verbose:
        print(sym, i, Y / S, Z / S)
    assert Z < S and Y * S < (S - Z) * radius // 4, (sym, i, Y, Z)
    return [v.fat(up(Y * S, S - Z)) for v in x], t


def points(x, d):
    s, a, y, h, b, c, e, w, m = x
    p = [(s - d, zero), (-s - d, zero)]
    for X, Y in [(a + d * b, y + d * c), (-a + d * b, y - d * c), (d * e, h)]:
        p.extend([(X, Y), (X, -Y)])
    return p


def restrict(x, t, sym, i, part):
    if sym:
        return [z.compose(T([0, S // 2])) for z in x], zero
    lo = isqrt(i * S * S // 5000)
    hi = isqrt((i + 1) * S * S // 5000) + 1
    if i == 0:
        if part:
            lo = S // 100
        else:
            hi = S // 100
    d = T([(lo + hi) // 2, (hi - lo + 1) // 2])
    xi = (100 * d * d - T([t.a[0]])) * 50
    return [z.compose(xi) for z in x], d


def hessian(x, d):
    p = points(x, d)
    w = x[7]
    H = [[zero] * 16 for _ in range(16)]
    Z = []
    for i, v in enumerate(p):
        q = (1 + dot(v, v)).inv()
        Z.extend([-4 * r * q * q for r in v])
        f = q * (7 + 4 * w * q)
        g = -q * q * (14 + 16 * w * q)
        for k in range(2):
            for l in range(2):
                H[2 * i + k][2 * i + l] = int(k == l) * f + g * v[k] * v[l]
        for j, u in enumerate(p[:i]):
            r = [a - b for a, b in zip(v, u)]
            r2 = dot(r, r)
            assert r2.low() > 0
            b = r2.inv()
            for k in range(2):
                for l in range(2):
                    a = int(k == l) * b - 2 * r[k] * r[l] * b * b
                    H[2 * i + k][2 * j + l] = H[2 * j + l][2 * i + k] = a
                    for m in (2 * i, 2 * j):
                        H[m + k][m + l] = H[m + k][m + l] - a
    # y0=y1, delta d=0. Vary s to make delta Z=0.
    # Flattened order x0,y0,...,x7,y7. Column i of the basis is
    # e_i + [i=3] e_1 + u[i] (e_0-e_2).
    ids = range(3, 16)
    assert (Z[2] - Z[0]).low() > 0
    b = (Z[2] - Z[0]).inv()
    u = {i: (Z[i] + (Z[1] if i == 3 else zero)) * b for i in ids}

    def bil(i, j):
        def col(k):
            return H[k][j] + (H[k][1] if j == 3 else zero) + (H[k][0] - H[k][2]) * u[j]

        return col(i) + (col(1) if i == 3 else zero) + (col(0) - col(2)) * u[i]

    A = {(i, j): bil(i, j) for i in ids for j in range(3, i + 1)}
    # Successive symmetric Schur complements on the lower triangle.
    for k in ids:
        a = A[k, k]
        assert a.low() > 0, (k, a.low() / S, a.a[0] / S)
        b = a.inv()
        for i in range(k + 1, 16):
            c = A[i, k] * b
            for j in range(k + 1, i + 1):
                A[i, j] = A[i, j] - c * A[j, k]


def pd(x, t, sym, i, part=0):
    global K
    K = 3
    v, d = restrict(x, t, sym, i, part)
    p = points(v, d)
    assert (v[0] - d).low() > 0
    # compare squared radii of the two real points with all others
    assert (dot(p[0], p[0]) - dot(p[6], p[6])).low() > 0
    for j in (2, 4):
        assert (dot(p[j], p[j]) - dot(p[1], p[1])).low() > 0
    assert v[7].low() > 0 and v[8].low() > 0
    hessian(v, d)
    K = 8


def dec(v):
    a, b = (v + ".").split(".")[:2]
    return int(a + b) * S // 10 ** len(b)


def between(x, l, r):
    assert x.low() > dec(l) and (-x).low() > -dec(r), (
        l,
        r,
        x.low() / S,
        -(-x).low() / S,
    )


def at(x, xi):
    return [v.compose(xi) for v in x]


def near(x, y):
    assert all((v - w).norm() < S // 10**8 for v, w in zip(x, y))


def verify(data):
    assert len(data) == 2 and list(map(len, data)) == [145, 55]
    branches = []
    for sym, A in enumerate(data):
        nodes = []
        for i, row in enumerate(A):
            x, t = validate(row, i, sym)
            if i:
                near(prev, at(x, T([-S // 2])))
            prev = at(x, T([S // 2]))
            pd(x, t, sym, i)
            if i == 0 and not sym:
                pd(x, t, sym, i, 1)
            if sym:
                R = system(x, t, True, False)[2]
                assert (-R.diff()).low() > 0
                between(10 * x[7].diff(), "0.66", "0.68")
            else:
                for k in (7, 8):
                    assert x[k].diff(2).low() > 0
                between(x[8], "3.04", "3.15")
            nodes.append(x)
        branches.append(nodes)
    A, B = branches
    # Match asymmetric origin with the twofold path, then bound speed gap.
    origin = at(A[0], T([-S // 2]))
    m0 = origin[8]
    near(origin, at(B[42], 500 * (m0 - T([dec("3.125")]))))
    for i, x in enumerate(A):
        if i < 70:
            for k in (66, 68):
                assert (T([k * S // 100]) * x[8].diff() - x[7].diff()).low() > 0
        else:
            for k in (66, 68):
                assert (origin[7] - x[7] + T([k * S // 100]) * (x[8] - m0)).low() > 0
    return branches


def arg(A, t):
    i = min(144, 50 * t // S)
    xi = 50 * t - (2 * i + 1) * S // 2
    assert 2 * abs(xi) <= S
    return i, xi


def val(A, t, k, der=False):
    i, xi = arg(A, t)
    x = A[i][k]
    return x.diff().compose(T([2 * xi])) if der else x.compose(T([xi]))


def isolate(A, l, r, k, target="0", der=False):
    l, r = dec(l), dec(r)
    assert (
        l < r
        and (-val(A, l, k, der)).low() > -dec(target)
        and val(A, r, k, der).low() > dec(target)
    )
    i, z = arg(A, l)
    assert i == arg(A, r)[0]
    return at(A[i], T([z], 50 * (r - l)))


def product(x, d):
    p = points(x, d)
    v = one
    for i, a in enumerate(p):
        q = (1 + dot(a, a)).inv()
        for b in p[:i]:
            u = [l - r for l, r in zip(a, b)]
            v = v * (2 * dot(u, u) * q * (1 + dot(b, b)).inv())
    return v


def compare(A, B, m, l, r):
    x = isolate(A, l, r, 8, m)
    j = min(54, (dec(m) - dec("3.04")) * 500 // S)
    y = at(B[j], T([500 * (dec(m) - dec("3.04")) - (2 * j + 1) * S // 2]))
    a = isqrt(dec(l) * S // 100)
    b = isqrt(dec(r) * S // 100) + 1
    return x, y, product(x, T([a], b - a)) - product(y, zero)


def conclusions(A, B):
    # Same prescribed angular speed on the stable portions.
    between(isolate(A, "2.469", "2.47", 7, "1.9")[8], "3.0906", "3.0909")
    assert (-B[12][7].compose(T([0]))).low() > -dec("1.9")
    assert B[12][7].compose(T([S // 2])).low() > dec("1.9")
    between(val(A, 0, 8), "3.12520429", "3.12520430")
    between(val(A, 0, 7), "1.93997232", "1.93997233")
    between(val(A, dec("2.9"), 8), "3.13318", "3.13319")
    f = isolate(A, "1.373062035", "1.373062037", 8, der=True)
    between(f[8], "3.05135154", "3.05135155")
    between(f[7], "1.87855144", "1.87855145")
    g = isolate(A, "1.507014473", "1.507014476", 7, der=True)
    between(g[7], "1.87814811", "1.87814812")
    between(g[8], "3.05192197", "3.05192198")
    x, y, p = compare(A, B, "3.12", "2.7872368538", "2.7872368542")
    between(x[7], "1.91901170", "1.91901171")
    between(y[7], "1.93646712", "1.93646713")
    assert p.low() > 0
    x, y, p = compare(A, B, "3.06", "1.8954366505", "1.8954366508")
    between(x[7], "1.88154132", "1.88154133")
    between(y[7], "1.89633085", "1.89633086")
    assert (-p).low() > 0
    assert (-compare(A, B, "3.0735530", "2.20492483536", "2.20492483556")[2]).low() > 0
    assert compare(A, B, "3.0735535", "2.20493396528", "2.20493396549")[2].low() > 0


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv) > 1 else "cert.json") as file:
        conclusions(*verify(json.load(file)))
    print(
        "PASS: both paths, joins, Hessians, transitions, velocities and product comparisons"
    )

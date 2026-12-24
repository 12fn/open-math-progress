"""Exact tests for the page "A simplex in a ball, and mirror images in its facets". Standard Python only.
Every number is a fraction, squares of lengths are used in place of lengths, and there is no rounding.
Run: python3 check.py (a few seconds). The tests do not replace the proof."""
from fractions import Fraction as F
from random import Random


def dot(a, b): return sum(p * q for p, q in zip(a, b))
def sub(a, b): return [p - q for p, q in zip(a, b)]
def d2(a, b): return dot(sub(a, b), sub(a, b))


def solve(M, b):
    """Solve M z = b exactly. None if M is singular."""
    n = len(M)
    A = [list(map(F, r)) + [F(t)] for r, t in zip(M, b)]
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return None
        A[i], A[p] = A[p], A[i]
        A[i] = [t / A[i][i] for t in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                A[r] = [s - A[r][i] * t for s, t in zip(A[r], A[i])]
    return [r[-1] for r in A]


def facets(V):
    """For each i a pair (g, e): the i-th barycentric coordinate of y is g.y + e. None if V is flat."""
    n = len(V) - 1
    out = []
    for i in range(n + 1):
        z = solve([list(v) + [1] for v in V], [int(j == i) for j in range(n + 1)])
        if z is None:
            return None
        out.append((z[:n], z[n]))
    return out


def bary(f, y): return dot(f[0], y) + f[1]


def mirror(f, y, factor=2):
    """Mirror image of y in the facet f, found from its normal g; with factor=1 the foot of the perpendicular."""
    t = factor * bary(f, y) / dot(f[0], f[0])
    return [p - t * g for p, g in zip(y, f[0])]


def circum2(V):
    """Square of the radius of the sphere through all vertices, and its centre."""
    c = solve([[2 * t for t in sub(v, V[0])] for v in V[1:]], [dot(v, v) - dot(V[0], V[0]) for v in V[1:]])
    return (d2(c, V[0]), c) if c else (None, None)


def mix(w, V): return [sum(a * v[k] for a, v in zip(w, V)) for k in range(len(V[0]))]


def weights(rng, m):
    w = [F(rng.choice((1, 2, 5, 30)) * rng.randint(1, 9)) for _ in range(m)]
    return [a / sum(w) for a in w]


def special_point(fs, c, V):
    """The point x of statement 3."""
    h = [bary(f, c) for f in fs]
    for j, t in enumerate(h):
        if t <= 0:
            return V[j]
    w = [dot(f[0], f[0]) / t for f, t in zip(fs, h)]   # 1 / (mu_i H_i^2)
    return mix([a / sum(w) for a in w], V)


print("1. The triangle of the page: vertices (0,5), (-4,-3), (4,-3), centre (0,0), radius 5")
T = [[F(0), F(5)], [F(-4), F(-3)], [F(4), F(-3)]]
ft = facets(T)
for x in ([F(0), F(1)], special_point(ft, [F(0), F(0)], T)):
    im = [mirror(f, x) for f in ft]
    print("   x =", *x, "| mirror images", *["(%s, %s)" % tuple(p) for p in im], "| squared distances", *[dot(p, p) for p in im])

print("2. Random simplices with fractions as coordinates")
rng = Random(24122026)
for n in (2, 3, 4, 5, 6):
    count = inside = 0
    least = None
    for trial in range(300 if n < 5 else 120):
        if trial % 2:
            V = [[F(rng.randint(-20, 20), rng.randint(1, 4)) for _ in range(n)] for _ in range(n + 1)]
        else:                                                                      # nearly regular
            p = F(round(100 * (1 - (n + 1)**.5) / n))
            V = [[p] * n] + [[F(100 * (i == j)) for j in range(n)] for i in range(n)]
            V = [[a + F(rng.randint(-9, 9), rng.randint(1, 4)) for a in v] for v in V]
        fs = facets(V)
        if fs is None:
            continue
        kind = trial % 3
        if kind == 0:
            R2, c = circum2(V)
        else:
            c = mix(weights(rng, n + 1), V) if kind == 1 else [F(rng.randint(-20, 20)) for _ in range(n)]
            R2 = max(d2(v, c) for v in V)
        inner = all(bary(f, c) > 0 for f in fs)
        x = mix(weights(rng, n + 1), V)
        dx = d2(x, c)
        best = None
        for f in fs:
            y = mirror(f, x)
            assert d2(y, c) == dx + 4 * bary(f, x) * bary(f, c) / dot(f[0], f[0])   # formula (1)
            assert d2(y, c) == d2(x, mirror(f, c))
            best = d2(y, c) if best is None else min(best, d2(y, c))
        assert best <= dx + 4 * (R2 - dx) / n**2 <= R2                             # Theorem (a)
        if inner:
            inside += 1
            q = 4 * (R2 - dx) / (best - dx) if best > dx else None
            least = q if least is None else min(least, q)
        z = special_point(fs, c, V)
        assert all(bary(f, z) >= 0 for f in fs)
        assert all(d2(mirror(f, z), c) <= R2 for f in fs)                          # Theorem (b)
        m = [(p + q) / 2 for p, q in zip(c, z)]
        assert all(4 * d2(mirror(f, c, 1), m) <= R2 for f in fs)                   # Theorem (c)
        C2, _ = circum2(V)
        new = [circum2(V[:i] + [x] + V[i + 1:])[0] for i in range(n + 1)]
        assert max(new) >= C2                                                      # Theorem (d)
        count += 1
    print(f"   n = {n}: {count} simplices, all four statements hold; the centre is inside in {inside} cases,"
          f" and there the smallest quotient (R^2 - |x-c|^2) / min d h is {float(least):.3f} (n^2 = {n * n})")

print("3. Regular simplices, x = centre: the constant n^2 is reached")
for k in (2, 3):
    n = 2**k - 1
    V = [[F((-1)**bin(i & j).count("1")) for j in range(1, n + 1)] for i in range(n + 1)]
    fs, o = facets(V), [F(0)] * n
    print(f"   n = {n}: (R^2 - |x-c|^2) / (d h) =", *{F(n) / (bary(f, o)**2 / dot(f[0], f[0])) for f in fs})

print("4. Flat simplices: the factor 2 of statement 1 cannot be larger (n = 3, R = 1)")
for t in (2, 10, 100):
    b, e = F(t * t - 1, t * t + 1), F(2 * t, t * t + 1)     # b^2 + e^2 = 1
    V = [[F(1), F(0), F(0)], [F(-1), F(0), F(0)], [F(0), b, e], [F(0), b, -e]]
    fs, o = facets(V), [F(0)] * 3
    p = [mirror(f, o, 1) for f in fs]
    print(f"   t = {t}: two feet have the distance {float(d2(p[0], p[1]))**.5:.6f}, so the smallest ball around the feet has at least half of it as radius")

print("5. The step from Egan's inequality: half axis a, distance D of the foci, K = a^2 - D^2/4")
count = [0, 0]
for a in range(1, 13):
    for D in range(0, 2 * a):
        for R in range(D + 1, 2 * a + 6):
            K, r = F(4 * a * a - D * D, 4), F(1, R)
            rho, OI = a / K, F(D, 2) / K
            assert rho**2 - OI**2 == 1 / K
            assert (OI**2 <= rho**2 - 2 * rho * r) == (4 * K <= R * R - D * D) == (2 * a <= R)
            for n in range(2, 9):
                assert (rho - n * r) * (rho + (n - 2) * r) == rho**2 - 2 * rho * r - n * (n - 2) * r * r
            count[2 * a <= R] += 1
print(f"   both identities hold, and the two inequalities agree: {count[1]} times true, {count[0]} times false")

print("6. Planted errors: five false statements must be recognised")
def says(text, false_statement):
    assert not false_statement
    print("   recognised:", text)
V = [[F(1), F(1), F(1)], [F(1), F(-1), F(-1)], [F(-1), F(1), F(-1)], [F(-1), F(-1), F(1)]]
o = [F(0)] * 3
says("the constant 10 in place of 9 for n = 3", min(d2(mirror(f, o), o) for f in facets(V)) <= F(12, 10))
says("statement 2 for a ball that does not contain the triangle", min(d2(mirror(f, [F(0), F(1)]), [F(0), F(0)]) for f in ft) <= 9)
says("all mirror images of every point lie in the ball", all(d2(mirror(f, [F(0), F(1)]), [F(0), F(0)]) <= 25 for f in ft))
says("statement 1 with the factor 21/10 (last simplex of part 4)", d2(p[0], p[1]) <= F(20, 21)**2)
A = [[F(-1), F(0)], [F(1), F(0)], [F(0), F(2)]]
says("statement 4 for a point on a side, without the flat triangle",
     max(circum2([A[0], [F(0), F(0)], A[2]])[0], circum2([[F(0), F(0)], A[1], A[2]])[0]) >= circum2(A)[0])
print("ALL TESTS PASS")

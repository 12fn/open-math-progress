"""Tests for the paper: exact identities, then floating-point tests on random tetrahedra, then planted errors.
Tests, not proofs. Fixed random seeds, one process, standard library only."""
import cmath
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import exact
import tetra as te

PI, S3, EPS = math.pi, math.sqrt(3), 1e-9
rad = math.radians
good = True


def report(text, ok):
    global good
    good &= bool(ok)
    print("  " + ("ok      " if ok else "WRONG   ") + text)


def random_weights(g, omitted, power=1):
    w = [0.0 if i == omitted else g.expovariate(1) ** power for i in range(4)]
    return tuple(x / sum(w) for x in w)


# ---------------------------------------------------------------- tetrahedra

REGULAR = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]


def random_tetrahedron(g, kind):
    """Edge lengths, longest edge 01 of length 1. Kinds: any, flat, thin, near regular, near E3 (ca = cb = da = db = 1),
    near E1 (abc equilateral, d close to its centre), obtuse faces."""
    N = lambda: g.gauss(0, 1)
    P = [[N(), N(), N()] for _ in range(4)]
    e = 10 ** g.uniform(-5, -0.7)
    if kind == "flat":
        P = [[x, y, z * e] for x, y, z in P]
    elif kind == "thin":
        t = 10 ** g.uniform(-2, 0)
        P = [[x, y * t, z * t] for x, y, z in P]
    elif kind == "near regular":
        P = [[r + e * x for r, x in zip(R, X)] for R, X in zip(REGULAR, P)]
    elif kind == "near E3":
        A = g.uniform(rad(1), rad(30))
        h = math.sqrt(math.cos(A) ** 2 - 0.25)
        Q = [(-.5, 0, 0), (.5, 0, 0), (0, h, math.sin(A)), (0, h, -math.sin(A))]
        P = [[r + e * x for r, x in zip(R, X)] for R, X in zip(Q, P)]
    elif kind == "near E1":
        Q = [(-.5, 0, 0), (.5, 0, 0), (0, S3 / 2, 0), (0, S3 / 6, 0)]
        P = [[r + e * x for r, x in zip(R, X)] for R, X in zip(Q, P)]
        P[3] = [g.uniform(-.1, .1), S3 / 6 + g.uniform(-.1, .1), g.uniform(.01, .2)]
    elif kind == "obtuse":
        P[0], P[1] = [-.5, 0, 0], [.5, 0, 0]
        P[2:] = [[g.choice((-.5, .5)) * g.uniform(.3, 1), .3 * N(), .3 * N()] for _ in range(2)]
    return te.normalise(te.edges_from_points(P))


KINDS = ("any", "flat", "thin", "near regular", "near E3", "near E1", "obtuse")


def usable(L):
    return min(L[i][j] for i in range(4) for j in range(i)) > 1e-3


# ---------------------------------------------------------------- 2. the distance

def isosceles_test(g, n, faces=None):
    """Tetrahedra with equal opposite edges are the plane modulo the half-turns about a lattice. So the distance has a second
    formula, without any unfolding. Returns the largest difference."""
    worst = 0.0
    for _ in range(n):
        while True:
            v, w = complex(1), cmath.rect(g.uniform(.4, 1.2), g.uniform(.5, PI / 2))
            a, b, c = sorted((abs(v), abs(w), abs(v - w)))
            if a * a + b * b > c * c * 1.0001:
                break
        x, y, z = abs(v), abs(w), abs(v - w)
        L = [[0, x, y, z], [x, 0, z, y], [y, z, 0, x], [z, y, x, 0]]
        place = {3: {0: 0j, 1: v, 2: w}, 0: {1: v, 2: w, 3: v + w}, 2: {0: 0j, 1: v, 3: v - w}, 1: {0: 0j, 2: w, 3: w - v}}
        for _ in range(12):
            f1, f2 = g.randrange(4), g.randrange(4)
            p, q = random_weights(g, f1), random_weights(g, f2)
            P, Q = [sum(u[i] * place[f][i] for i in place[f]) for u, f in ((p, f1), (q, f2))]
            true = min(abs(sg * P + 2 * (i * v + j * w) - Q) for sg in (1, -1) for i in range(-4, 5) for j in range(-4, 5))
            worst = max(worst, abs(te.rho(L, p, q, faces) - true))
    return worst


def mesh_distance(L, x, y, m):
    """Shortest path from x to y that changes the face only in one of m - 1 points on each edge or in a vertex (Dijkstra). It is
    a path on the surface, so it is never shorter than rho. No unfolding of two faces is used."""
    W = [x, y] + [te.vertex(i) for i in range(4)]
    W += [tuple((1 - t / m) * (k == i) + t / m * (k == j) for k in range(4)) for i in range(4) for j in range(i) for t in range(1, m)]
    face = []
    for f in range(4):
        pos = te.face_layout(L, f)
        face.append({n: sum(w[i] * pos[i] for i in pos) for n, w in enumerate(W) if w[f] == 0})
    dist, left = [math.inf] * len(W), set(range(len(W)))
    dist[0] = 0.0
    while True:
        n = min(left, key=dist.__getitem__)
        if n == 1:
            return dist[1]
        left.remove(n)
        for points in face:
            if n in points:
                for k, z in points.items():
                    dist[k] = min(dist[k], dist[n] + abs(z - points[n]))


def mesh_test(g, n, crossing=True):
    """Smallest and largest value of mesh_distance - rho on tetrahedra of all kinds."""
    low, high = 9.0, -9.0
    for i in range(n):
        L = random_tetrahedron(g, KINDS[i % 7])
        x, y = [random_weights(g, g.randrange(4), 1 + i % 3) for _ in "xy"]
        d = mesh_distance(L, x, y, 16) - te.rho(L, x, y, crossing=crossing)
        low, high = min(low, d), max(high, d)
    return low, high


# ---------------------------------------------------------------- 3. the theorem

def farthest(L, m, g, tries, steps):
    """Lower bound for max rho(m, .): random points, then a search from the best one."""
    best, y = 0.0, None
    for i in range(tries):
        z = te.vertex(i) if i < 4 else random_weights(g, g.randrange(4), 1 + i % 2)
        r = te.rho(L, m, z)
        if r > best:
            best, y = r, z
    size = .2
    for _ in range(steps):
        om = y.index(0.0)
        z = [0.0 if i == om else abs(t + size * g.gauss(0, 1)) for i, t in enumerate(y)]
        z = tuple(t / sum(z) for t in z)
        r = te.rho(L, m, z)
        if r > best:
            best, y = r, z
        else:
            size *= .88
    return best


def theorem_test(g, n, m=te.MID):
    """Largest rho(m, y)/Diam for each kind."""
    out = {}
    for kind in KINDS:
        top = 0.0
        for _ in range(n):
            L = random_tetrahedron(g, kind)
            if usable(L):
                top = max(top, farthest(L, m, g, 14, 45) / te.diameter(L))
        out[kind] = top
    return out


# ---------------------------------------------------------------- 4. the steps of the proof

def level(u, v, F):
    """w(u): the angle in [T, T + 180] with |(u, v) - (cos w, sin w)/2|^2 = F, or None."""
    D = math.hypot(u, v)
    t = D - (F - .25) / D
    return math.atan2(v, u) + math.acos(t) if abs(t) <= 1 else None


def two_angles(l, p, q):
    """phi = bac + ca'b and psi = abc + cba' for |ab| = 1, |a'b| = l, |ca| = |ca'| = p, |cb| = q."""
    ac = lambda z: math.acos(max(-1.0, min(1.0, z)))
    return (ac((1 + p * p - q * q) / (2 * p)) + ac((l * l + p * p - q * q) / (2 * p * l)),
            ac((1 + q * q - p * p) / (2 * q)) + ac((l * l + q * q - p * p) / (2 * q * l)))


def steps(l, p, q, x, v, F, sub=0.0, factor=2.0, stretch=1.0):
    """Margins of the inequalities of Sections 4 to 6 for a = (0, 0), b = (l, 0), |ca| = p, |cb| = q, y = (x, v) with x <= l/2.
    All must be >= 0. The last three arguments plant errors."""
    C, K = l / 2, math.sqrt(4 * F / 3)
    A = math.acos(C)
    S = PI / 3 + A - sub
    phi, psi = two_angles(l, p, q)
    out = {"2 phi + psi <= 3S": 3 * S - 2 * phi - psi, "phi + 2 psi <= 3S": 3 * S - phi - 2 * psi}
    wx, wC, wz = level(x, v, F), level(C, v, F), level(l - x, v, F)
    if None in (wx, wC, wz):
        return dict(out, exists=-1.0)
    out["phi >= w(x), psi >= w(l - x)"] = min(phi - wx, psi - wz)
    out["w(u) >= 60 + T(u)"] = min(wx - math.atan2(v, x), wC - math.atan2(v, C)) - PI / 3

    def h(u):
        w = level(u, v, F)
        j = math.atan2(v - math.sin(w) / 2, u - math.cos(w) / 2)
        return 2 * math.cos(j) / math.sin(w - j), j
    (h1, j1), (h2, _) = h(x), h(l - x)
    out["cos j >= 1/2"] = math.cos(j1) - .5
    out["h > 0"] = min(h1, h2)
    out["h(u2) <= 2 h(u1)"] = factor * h1 - h2
    out["w(C) <= S"] = S - wC
    k = math.sqrt((stretch * K) ** 2 - v * v)
    X = l - k
    tX, Tx = math.atan2(v, X), math.atan2(v, x)
    far = lambda w: abs(complex(X, v) - cmath.rect(1, w))
    out["v/sqrt3 <= X <= x"] = min(X - v / S3, x - X)
    out["|B X_b| >= K"] = far(wC) - K
    out["|b_1 X_b| >= K"] = far(phi) - K
    lo, hi = wx - Tx, 2 * PI - (wx - Tx)
    out["|b_2 X_b| >= K"] = min(far(Tx - lo - (hi - lo) * i / 6) for i in range(7)) - K
    out["2 sin phi >= sqrt3/2"] = 2 * math.sin(phi) - S3 / 2
    return out


def abstract_test(g, n, **planted):
    low, count = {}, 0
    while count < n:
        l = 1 + g.random() ** g.choice((1, 3))
        p, q = [1 - .6 * g.random() ** g.choice((1, 2, 4, 8)) for _ in "ab"]
        cx = (l * l + p * p - q * q) / (2 * l)
        if p + q <= l or p + q < 1 or cx * cx >= p * p:
            continue
        cy = math.sqrt(p * p - cx * cx)
        w = [g.expovariate(1) for _ in range(3)]
        x, v = (w[0] * cx + w[1] * l) / sum(w), w[0] * cy / sum(w)
        phi, psi = two_angles(l, p, q)
        fF = lambda u, w: u * u + v * v + .25 - u * math.cos(w) - v * math.sin(w)
        F = min(fF(x, phi), fF(l - x, psi)) * (1 - .1 * g.random() ** 3)
        K = math.sqrt(4 * max(F, 0) / 3)
        if K < 1 or F > 9 / 4 or max(math.hypot(x, v), math.hypot(l - x, v)) > K:
            continue
        if x > l / 2:
            x, p, q = l - x, q, p
        count += 1
        for name, m in steps(l, p, q, x, v, F, **planted).items():
            low[name] = min(low.get(name, 9.0), m)
    return low


def main_case_figure(L, y):
    """For y in the face bcd with a shortest path from a across cd: l, x, v, r, s, and the map from the frame of the paper back
    to weights on acd and on bcd."""
    pos = te.face_layout(L, 0)
    a1 = te.other_side(pos[2], pos[3], L[2][0], L[3][0], pos[1])
    Y, b = sum(y[i] * pos[i] for i in pos), pos[1]
    e = (b - a1) / abs(b - a1)
    z = (Y - a1) / e
    e, z, flip = (e, z, False) if z.imag >= 0 else (e, z.conjugate(), True)
    back = lambda X: a1 + (X.conjugate() if flip else X) * e
    return abs(b - a1), z.real, z.imag, abs(Y - a1), abs(Y - b), back, {0: a1, 2: pos[2], 3: pos[3]}, pos


def real_test(g, n):
    """Real tetrahedra. F = rho(o, y)^2, K = sqrt(4F/3). If K >= 1 and r, s <= K, then the test point is on the surface where the
    paper says, and its true distance from b or a is at least K. Returns the number of cases and the smallest margins."""
    count, dist, place, trial = 0, 9.0, 9.0, 0
    while count < n:                    # K >= 1 occurs in these two kinds; it was not found in the others
        trial += 1
        L = random_tetrahedron(g, ("near E3", "near regular")[trial % 2])
        if not usable(L):
            continue
        for _ in range(8):
            y = random_weights(g, 0)
            if g.random() < .5:
                y = tuple(t * (.1 if i == 1 else 1) for i, t in enumerate(y))
                y = tuple(t / sum(y) for t in y)
            l, x, v, r, s, back, acd, bcd = main_case_figure(L, y)
            a, b = te.vertex(0), te.vertex(1)
            if te.rho(L, a, y) < r - 1e-12:
                continue
            K = te.rho(L, te.MID, y) * 2 / S3
            if K < 1 or max(r, s) > K:
                continue
            k = math.sqrt(K * K - v * v)
            if x <= l / 2:
                source, X, W = b, complex(l - k, v), te.weights(acd, 1, back(complex(l - k, v)))
            else:
                source, X, W = a, complex(k, v), te.weights(bcd, 0, back(complex(k, v)))
            count += 1
            place = min(place, min(W))
            if min(W) >= -1e-12:
                W = tuple(max(t, 0.0) for t in W)
                dist = min(dist, te.rho(L, source, W) - K)
    return count, dist, place


# ---------------------------------------------------------------- 5. equality

def e3(A):
    return te.edges_from_points([(-.5, 0, 0), (.5, 0, 0), (0, math.sqrt(math.cos(A) ** 2 - .25), math.sin(A)),
                                 (0, math.sqrt(math.cos(A) ** 2 - .25), -math.sin(A))])


def main():
    print("1. Exact identities (polynomials over Q(sqrt3) modulo sin^2 + cos^2 = 1) and constants")
    for name, z in exact.identities():
        report(name, not z.t)
    for name, z in exact.constants():
        report(name, z)

    print("2. The distance function")
    d = isosceles_test(random.Random(1), 400)
    report("4800 pairs of points on 400 tetrahedra with equal opposite edges, against the lattice formula: difference < 1e-9", d < 1e-9)
    g, worst = random.Random(2), 0.0
    for i in range(700):
        L = random_tetrahedron(g, KINDS[i % 7])
        if usable(L):
            y = random_weights(g, 0)
            pos, im = te.images(L, 0)
            Y = sum(y[j] * pos[j] for j in pos)
            worst = max(worst, abs(min(abs(Y - z) for z in im) - te.rho(L, te.vertex(0), y)))
    report("700 distances from a vertex to a point of the opposite face, against the least distance of three images: < 1e-9", worst < 1e-9)
    low, high = mesh_test(random.Random(14), 3000)
    report("3000 pairs of points on tetrahedra of all kinds, against shortest paths in a graph: never longer, less than 0.05 shorter", low > -EPS and high < .05)
    one = [[float(i != j) for j in range(4)] for i in range(4)]
    report("regular tetrahedron with edge 1: Diam = 2/sqrt3, midpoints of opposite edges at distance 1",
           abs(te.diameter(one) - 2 / S3) < EPS and abs(te.rho(one, te.MID, (0, 0, .5, .5)) - 1) < EPS)
    g = random.Random(3)
    low = min(max(farthest(one, x, g, 60, 60) for _ in range(8)) for x in [random_weights(g, 3) for _ in range(40)])
    report("regular tetrahedron: from each of 40 random points some point at distance > 0.999", low > .999)

    print("3. The theorem: largest rho(o, y)/Diam found, o the midpoint of a longest edge; the bound is sqrt3/2 = 0.866025")
    n = 200
    for kind, top in theorem_test(random.Random(4), n).items():
        report(f"{kind:13s} {n} tetrahedra, 59 points each: {top:.4f}", top < S3 / 2 + EPS)

    print("4. The steps of the proof")
    low = abstract_test(random.Random(5), 30000)
    for name, m in low.items():
        report(f"{name:30s} for 30000 plane figures", m > -1e-7)
    count, dist, place = real_test(random.Random(6), 6000)
    report(f"{count} positions on real tetrahedra: the test point is on the surface, at distance >= K from b or a", dist > -EPS and place > -EPS)

    print("5. Equality rho(o, y) = (sqrt3/2) Diam for other tetrahedra")
    ok = True
    for i in range(1, 31):
        A = rad(i)
        L = e3(A)
        ok &= abs(te.diameter(L) - 2 / S3 * math.sin(PI / 3 + A)) < EPS
        ok &= abs(te.rho(L, te.MID, (0, 0, .5, .5)) - math.sin(PI / 3 + A)) < EPS
    report("ca = cb = da = db = 1, |cd| = 2 sin A, A = 1, ..., 30 degrees: Diam = (2/sqrt3) sin(60 + A), rho(o, mid cd) = sin(60 + A)", ok)
    g, ok = random.Random(7), True
    for _ in range(300):
        r, t = .05 * g.random(), g.uniform(0, 2 * PI)
        L = te.edges_from_points([(-.5, 0, 0), (.5, 0, 0), (0, S3 / 2, 0), (r * math.cos(t), S3 / 6 + r * math.sin(t), g.uniform(.001, .05))])
        ok &= abs(te.diameter(L) - 1) < EPS and abs(te.rho(L, te.MID, te.vertex(2)) - S3 / 2) < EPS
    report("abc equilateral with edge 1, d close to its centre, 300 cases: Diam = 1, rho(o, c) = sqrt3/2", ok)

    print("6. Planted errors")
    g = random.Random
    top = max(theorem_test(g(8), 12).values())
    report("caught: 0.86 in place of sqrt3/2", top > .86 + 1e-4)
    report("caught: the midpoint of the edge ac, not a longest one", max(theorem_test(g(9), 12, (.5, 0., .5, 0.)).values()) > S3 / 2 + 1e-3)
    report("caught: paths that cross at most two faces", isosceles_test(g(1), 100, 2) > 1e-3)
    report("caught: segments that do not cross the common edges", mesh_test(g(14), 3000, False)[1] > .1)
    phi, psi = two_angles(.8, math.sqrt(1.64 - 1.6 * math.cos(.3)), 1)
    report("caught: |a'b| < 1 allowed (then 2 phi + psi <= 3S fails)", 2 * phi + psi > PI + 3 * math.acos(.4) + 1e-3)
    m = abstract_test(g(11), 8000, sub=rad(1))
    report("caught: S smaller by one degree", min(m["2 phi + psi <= 3S"], m["w(C) <= S"]) < -1e-3)
    m = abstract_test(g(12), 8000, factor=1.0)
    report("caught: h(u2) <= h(u1) in place of h(u2) <= 2 h(u1)", m["h(u2) <= 2 h(u1)"] < -1e-3)
    m = abstract_test(g(13), 8000, stretch=1.02)
    report("caught: test point 2 percent too far from b", m["|B X_b| >= K"] < -1e-3)
    bad = exact.f(exact.half * exact.c + exact.half * exact.R3 * exact.s) - exact.Fr(3, 4) * ((exact.T3 * (2 * exact.s + exact.v)) ** 2 + exact.v ** 2)
    report("caught: a wrong sign in (9)", bool(bad.t))
    print("ALL TESTS PASS" if good else "A TEST FAILED")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())

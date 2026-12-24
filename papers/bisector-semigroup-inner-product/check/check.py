"""Exact tests for the paper: the counterexamples, the plane case, and single steps of the proof on examples. Whole numbers and fractions only.
Norms are compared by a function n with n(x) <= n(y) exactly if |x| <= |y|: the norm itself, its square or its fourth power.
These are tests, not proofs. Every test is run a second time with a planted error, and then it has to fail. Standard library only."""
import random
import sys
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    sys.exit("do not use python -O: it switches off the assert statements")
rnd = random.Random(2022)


def need(ok, message):
    assert ok, message


add = lambda x, y: tuple(p + q for p, q in zip(x, y))
sub = lambda x, y: tuple(p - q for p, q in zip(x, y))
mul = lambda t, x: tuple(t * p for p in x)
dot = lambda f, x: sum(p * q for p, q in zip(f, x))
l1 = lambda x: sum(map(abs, x))
linf = lambda x: max(map(abs, x))
faces = lambda fs: lambda x: max(abs(dot(f, x)) for f in fs)            # a norm whose unit ball is a polygon or a polytope
fourth = lambda fs: lambda x: sum(dot(f, x) ** 4 for f in fs)           # the fourth power of a strictly convex norm
closer = lambda n, x, a: n(sub(x, a)) < n(x)                            # x is in L_a
half = lambda n, x, a: n(sub(x, a)) <= n(x)                             # x is in S_a
vec = lambda d, k=6: tuple(rnd.randint(-k, k) for _ in range(d))


def rank(rows):
    rows, r = [list(map(Q, v)) for v in rows], 0
    for c in range(len(rows[0])):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            t = rows[i][c] / rows[r][c]
            rows[i] = [u - t * v for u, v in zip(rows[i], rows[r])]
        r += 1
    return r


def forms(d, k):
    """k random linear forms in d variables, together of rank d."""
    while True:
        fs = [vec(d, 4) for _ in range(k)]
        if rank(fs) == d:
            return fs


def hand(error):
    """The two examples of the introduction, with a = (1,1,1), and two examples of the kind of Zbaganu's Proposition 5."""
    a = (1, 1, 1 + error)
    need([l1(v) for v in ((-4, 1, 1), sub((-4, 1, 1), a), (1, -4, 1), sub((1, -4, 1), a), (-3, -3, 2), sub((-3, -3, 2), a))] == [6, 5, 6, 5, 8, 9], "l_1")
    need([linf(v) for v in ((-2, -2, 4), sub((-2, -2, 4), a), (-2, 4, -2), sub((-2, 4, -2), a), (-4, 2, 2), sub((-4, 2, 2), a))] == [4, 3, 4, 3, 4, 5], "l_inf")
    for n, a, x, y in ((l1, a, (-4, 1, 1), (1, -4, 1)), (linf, a, (-2, -2, 4), (-2, 4, -2)),
                       (l1, (4, 4, 4), (3, 5, -5), (3, -5, 5)), (linf, (-1, 1, 1), (3, -3, 6), (3, 6, -3))):
        z = add(x, y)
        need(closer(n, x, a) and closer(n, y, a) and n(sub(z, a)) > n(z), "not a counterexample")
    return "l_1 and l_infinity of dimension 3: x and y are closer to a, x + y is closer to 0 (4 examples)"


def plane(error):
    """L_a + L_a in L_a for every norm in the plane (Zbaganu, Theorem 1(i)). Error: S_a instead of L_a."""
    inside, pairs = half if error else closer, 0
    for _ in range(150):
        n, a = faces(forms(2, rnd.randint(2, 5))), (0, 0)
        while a == (0, 0):
            a = vec(2, 5)
        side = [x for x in product(range(-9, 10), repeat=2) if inside(n, x, a)]
        for _ in range(400 if side else 0):
            x, y = rnd.choice(side), rnd.choice(side)
            need(inside(n, add(x, y), a), "a sum leaves the set")
            pairs += 1
    return f"plane, 150 polygons as unit balls: L_a + L_a in L_a for {pairs} pairs of whole points"


def flat(error):
    """A segment u, u+b in the unit sphere: x = 2u+b and -x are both in M_b, and their sum 0 is not in S_b."""
    count = 0
    for _ in range(6000):
        n = faces(forms(2, rnd.randint(2, 5)))
        u, b = vec(2), vec(2, 3)
        if b == (0, 0) or not n(u) == n(add(u, b)) == n(add(mul(2, u), b)) / Q(2):
            continue
        b = mul(1 + error, b)
        x = add(mul(2, u), b)
        need(n(x) == n(sub(x, b)) and n(mul(-1, x)) == n(add(x, b)), "x or -x is not in M_b")
        count += 1
    need(count > 100, "too few examples")
    return f"flat segments in the unit sphere: x and -x are on the same bisector ({count} examples)"


def bisector(error):
    """The function m of the plane case, for strictly convex norms: enclosures of length 2^-40 with fractions."""
    width, low = Q(1, 2 ** 40), 9
    for _ in range(12):
        n, a, e = fourth(forms(2, 3)), vec(2, 4), vec(2, 4)
        if a[0] * e[1] == a[1] * e[0]:
            continue
        a, e = tuple(map(Q, a)), tuple(map(Q, e))
        known = {}

        def m(s):
            """lo < m(s) <= hi, by halving: s*e + t*a is in S_a exactly for t >= m(s)."""
            if s not in known:
                lo, hi = Q(-64), Q(64)
                inside = lambda t: half(n, add(mul(s, e), mul(t, a)), a)
                need(inside(hi) and not inside(lo), "start")
                while hi - lo > width:
                    t = (lo + hi) / 2
                    lo, hi = (lo, t) if inside(t) else (t, hi)
                known[s] = lo, hi
            return known[s]

        need(m(Q(0))[1] == Q(1, 2), "m(0) is not 1/2")
        for _ in range(12):
            s, r, k = Q(rnd.randint(-12, 12), 4), Q(rnd.randint(-12, 12), 4), 1 + Q(rnd.randint(1, 8), 4)
            need(abs(sum(m(s)) + sum(m(-s)) - 2) <= 2 * width, "m(-s) = 1 - m(s)")
            need(m(k * s)[1] < k * m(s)[0], "m(ks) < k m(s)")
            room = m(s)[0] + m(r)[0] - error - m(s + r)[1]
            need(room > 0, "m(s+r) < m(s) + m(r)")
            low = min(low, room)
    return f"plane, strictly convex: m(-s) = 1 - m(s), m(ks) < k m(s) and m(s+r) < m(s) + m(r); smallest room {float(low):.4f}"


def euclidean(error):
    """An inner product with whole numbers in dimension 3: x, y in S_a give x + y in L_a. Error: a fourth power is added to its square."""
    pairs = 0
    for _ in range(60):
        fs, a = forms(3, 3), vec(3, 4)
        n = lambda x: sum(dot(f, x) ** 2 for f in fs) if not error else sum(dot(f, x) ** 4 for f in fs)
        side = [x for x in (vec(3, 9) for _ in range(300)) if a != (0, 0, 0) and half(n, x, a)]
        for _ in range(600 if side else 0):
            need(closer(n, add(rnd.choice(side), rnd.choice(side)), a), "a sum leaves the set")
            pairs += 1
    return f"inner products in dimension 3: S_a + S_a in L_a for {pairs} pairs of whole points"


def others(error):
    """Norms in dimension 3 without an inner product: x, y in L_a with x + y outside, found among small whole points."""
    e = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    square = lambda x: dot(x, x)
    norms = [("l_1", l1), ("l_inf", linf), ("l_4", fourth(e)), ("l_6", lambda x: sum(p ** 6 for p in x)), ("cylinder", lambda x: max(x[0] ** 2 + x[1] ** 2, x[2] ** 2)),
             ("hexagonal prism", faces([(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)])), ("fourth powers", fourth(e + ((1, 1, 1), (1, -1, 0))))]
    norms += [("Euclidean", square)] if error else []
    out = []
    for name, n in norms:
        found = None
        for a in ((1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3), (2, 1, 0)):
            side = [x for x in product(range(-6, 7), repeat=3) if closer(n, x, a)]
            side.sort(key=lambda x: n(sub(x, a)) - n(x), reverse=True)       # points near the bisector first
            side = side[:400]
            found = found or next(((a, x, y) for i, x in enumerate(side) for y in side[i:] if not closer(n, add(x, y), a)), None)
        need(found, f"no example for {name}")
        out.append(name)
    return "dimension 3, no inner product: L_a + L_a leaves L_a for " + ", ".join(out)


def slopes(fs, x, c):
    """The right derivatives at 0 of |x + e*c| and |x - e*c| in e, for the polygonal norm with the forms fs."""
    top = faces(fs)(x)
    active = [dot(f, c) * (1 if dot(f, x) > 0 else -1) for f in fs if abs(dot(f, x)) == top]
    return max(active), max(-v for v in active)


def grow(error):
    """Lemma 3 in the plane, where every norm has (M with open sets): if the norm grows from x and from y in the direction c, then also from x + y.
    For a polygonal norm it grows exactly if the right derivative is positive. Error: >= 0 instead of > 0."""
    count = 0
    grows = lambda fs, x, c: slopes(fs, x, c)[0] > 0 or (error and slopes(fs, x, c)[0] == 0)
    while count < 4000:
        fs, c = forms(2, rnd.randint(2, 5)), vec(2, 4)
        for _ in range(40):
            x, y = vec(2), vec(2)
            z = add(x, y)
            if (0, 0) in (x, y, z, c) or not (grows(fs, x, c) and grows(fs, y, c)):
                continue
            need(grows(fs, z, c), "it does not grow from x + y")
            count += 1
    return f"Lemma 3 in the plane, polygonal norms: growth from x and y gives growth from x + y ({count} cases)"


def chord(error):
    """Proposition 4 on two unit balls with flat pieces: the longest chord p, q of a face gives points that contradict (M with open sets).
    Cube: the face is a square. Cylinder: the face is a segment, and the norm is compared by its square. Error: p is no end of a longest chord."""
    steps = [Q(k, 12) for k in range(1, 13)]
    p, q, c = (1, 1, 1 - error), (1, -1, -1), (0, 1, -1)
    for e in steps:
        for s in (e, -e):
            need(linf(add(p, mul(s, c))) > 1 and linf(add(q, mul(s, c))) > 1, "p + e*c or q + e*c is in the face")
            b = mul(s, c)
            x, y = add(p, b), add(q, b)
            need(closer(linf, x, b) and closer(linf, y, b) and not closer(linf, add(x, y), b), "cube")
    n = lambda x: max(x[0] ** 2 + x[1] ** 2, x[2] ** 2)
    p, q = (1, 0, 1), (1, 0, -1)
    a, c = sub(q, p), (0, 1, 0)
    b = add(a, mul(2, c))                                               # |a| = 2 and |c| = 1
    need(n(a) == n(mul(2, c)) == n(sub(b, a)) == 4, "the norms of a and b - a")
    for e in steps:
        need(n(add(p, mul(e, b))) > 1 and n(sub(q, mul(e, b))) > 1, "p + e*b or q - e*b is in the face")
    b = mul(Q(1, 4), b)
    x, y = add(p, b), sub(b, q)
    need(closer(n, x, b) and closer(n, y, b) and not closer(n, add(x, y), b), "cylinder")
    return "Proposition 4 on a cube and a cylinder: the longest chord of a face gives x, y in L_b with x + y outside"


def additive(error):
    """Lemma 5 fails without (M): for l_4 in dimension 3 there are x, y orthogonal to a with x + y not orthogonal to a. In the plane there are none.
    x is orthogonal to a exactly if the sum of x_i^3 a_i is 0. Error: the Euclidean norm, where the sum of x_i a_i counts."""
    k = 1 if error else 3
    n = lambda x: sum(p ** (k + 1) for p in x)
    test = lambda x, a: sum(p ** k * q for p, q in zip(x, a)) == 0
    least = lambda x, a: all(n(add(x, mul(Q(s, 24), a))) >= n(x) for s in range(-48, 49))
    bad = {}
    for d in (2, 3):
        bad[d] = 0
        for a in product(range(-2, 3), repeat=d):
            side = [x for x in product(range(-2, 3), repeat=d) if any(a) and test(x, a)]
            for x in side:
                need(least(x, a), "the criterion for x")
            for x, y in product(side, repeat=2):
                if not test(add(x, y), a):
                    need(not least(add(x, y), a), "the criterion for x + y")
                    bad[d] += 1
    need(bad[2] == 0, "a pair in the plane")
    need(bad[3] > 0, "no pair in dimension 3")
    return f"Lemma 5 for l_4: orthogonality is additive in the plane, but not in dimension 3 ({bad[3]} pairs of small whole points)"


def slide(error):
    """Lemma 6: with the right derivative m of |p + t*z| at t = s, the point y = p + s*z is orthogonal to b = z - (m/|y|)*y. Polygonal norms in dimension 3.
    Orthogonal means that both one-sided derivatives are >= 0. Error: m + 1 instead of m."""
    count = 0
    for _ in range(300):
        fs = forms(3, rnd.randint(3, 7))
        n = faces(fs)
        for _ in range(10):
            p, z, s = vec(3), vec(3), Q(rnd.randint(-12, 12), 6)
            if rank([p, z]) < 2:
                continue
            y = add(p, mul(s, z))
            m = slopes(fs, y, z)[0] + error
            need(all(n(add(p, mul(t, z))) >= n(y) + m * (t - s) for t in (s + Q(k, 8) for k in range(-16, 17))), "m is not the slope of a line of support")
            b = sub(z, mul(m / Q(n(y)), y))
            need(min(slopes(fs, y, b)) >= 0, "y is not orthogonal to b")
            count += 1
    return f"Lemma 6, polygonal norms in dimension 3: y is orthogonal to b ({count} cases)"


def reflection(error):
    """Proposition 7 and Lemma 8 for inner products in dimension 3: f_w(x) = B(w,x)/B(w,w) gives a reflection that preserves the norm, the map T
    exchanges u and v, and f_u(v) = f_v(u). Here |u| = |v|, not 1. Error: the standard product of R^3 instead of B in f_w."""
    count = 0
    for _ in range(400):
        fs = forms(3, 3)
        B = lambda x, y: sum(dot(f, x) * dot(f, y) for f in fs)
        G = dot if error else B
        F = lambda w, x: G(w, x) / Q(G(w, w))
        mirror = lambda w, x: sub(x, mul(2 * F(w, x), w))
        w, x, u = vec(3), vec(3), vec(3)
        if (0, 0, 0) in (w, x, u):
            continue
        need(F(w, w) == 1 and B(mirror(w, x), mirror(w, x)) == B(x, x), "the reflection changes the norm")
        v = mirror(w, u)                                                 # a vector with the norm of u
        r = add(u, v)
        if r == (0, 0, 0):
            continue
        T = lambda x: mul(-1, mirror(r, x))
        need(F(r, u) == F(r, v) == Q(1, 2) and T(u) == v and T(v) == u and T(T(x)) == tuple(x), "T does not exchange u and v")
        need(F(u, v) == F(v, u) and F(v, x) == F(u, T(x)), "f_u(v) = f_v(u)")
        count += 1
    return f"Proposition 7 and Lemma 8 for inner products: reflections, and an isometry that exchanges u and v ({count} cases)"


tests = [(hand, 1), (plane, 1), (flat, 1), (bisector, 1), (euclidean, 1), (others, 1), (grow, 1), (chord, 1), (additive, 1), (slide, 1), (reflection, 1)]
for test, _ in tests:
    print("ok  ", test(0), flush=True)
caught = 0
for test, error in tests:
    try:
        test(error)
        print("MISSED: planted error in", test.__name__)
    except AssertionError as why:
        caught += 1
        print(f"planted error in {test.__name__}: noticed ({why})")
print(f"planted errors noticed: {caught} of {len(tests)}")
if caught < len(tests):
    sys.exit("TESTS FAILED")
print("ALL TESTS PASS")

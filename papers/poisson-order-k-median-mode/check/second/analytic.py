"""Second program for the analytic part. It was written by the AI referee from the text of the proof, without use of bounds.py, and tidied for this repository.
Differences to the first program: the terms of the remainder are entered one by one, odd absolute moments are bounded by the inequality of Cauchy and Schwarz,
the exact values of a, h/g and g are used, terms without the factor E use the exponent 1, and the margins are formed in another way.
No assert statements are used."""
from math import comb
from mpmath import iv, mp, mpf

iv.dps = 30
I = iv.mpf
S0 = ["1.2", "1.3", "1.4", "1.5", "1.6"]


def hi(x):
    return I(mpf(x.b))


def lo(x):
    return I(mpf(x.a))


def odd_product(n):
    "(n-1)!! for even n"
    r = 1
    for i in range(1, n, 2):
        r *= i
    return r


def mom(i, s):
    if i % 2:
        raise ArithmeticError("odd moment")
    return I(odd_product(i)) / (s ** (i // 2) * iv.sqrt(s))


def mabs(i, p, xi, s):
    "upper bound of the moment of y^i |xi-y^2|^p"
    if p % 2 == 0:
        return hi(sum((comb(p, j) * xi ** (p - j) * (-1) ** j * mom(i + 2 * j, s) for j in range(p + 1)), I(0)))
    return hi(iv.sqrt(mabs(i, p - 1, xi, s) * mabs(i, p + 1, xi, s)))


def coefficients(Kinv, L, c, kapinv):
    return [hi(x) for x in (iv.sqrt(6 * c / (64 * L)), (6 - kapinv) / (40 * L), (4 - kapinv) / (20 * L),
                            I(3) / 140 / c ** 3 / L ** 2, I(3) / 140 / c ** 4 / L ** 2, Kinv ** 2 / (L * c))]


def omega(K, s0):
    D = max(hi(iv.sin(s0) / (K * iv.sin(s0 / K))).b, hi(1 / (K * iv.sin(2 * iv.pi / K))).b)
    return (1 - I(D)) / 2


def R(q, xi, K, L, s0, Kinv, c, kapinv, thetas=(I(1) / 2, I(3) / 4)):
    g, a, hg, a6, h7g, e = coefficients(Kinv, L, c, kapinv)
    h = hi(hg * g)
    s, one = 1 - s0 ** 2 / 20, I(1)
    t0 = 2 * s0 / K
    w = 1 + t0 ** 2 / 24 * (1 + I(4) / 100 * t0 ** 2)
    Y2 = lo(L * c * s0 ** 2 / 6)
    r = a6 * mabs(q + 7, 1, xi, one)
    r += a * a / 2 * mabs(q + 9, 1, xi, s) + e * e * mabs(q + 5, 1, xi, s) + a * e * w * mabs(q + 7, 1, xi, s)
    for cf, pw in ((a * w, 4), (e * w, 2)):
        r += cf * (hg * mom(q + 5 + pw, s) + g * g / 6 * mabs(q + 3 + pw, 3, xi, s))
    rho = h7g * mom(q + 7, s)
    rho += hg / 6 * (3 * g * g * mabs(q + 7, 2, xi, s) + 3 * g * h * mabs(q + 11, 1, xi, s) + h * h * mom(q + 15, s))
    for j in range(5):
        rho += I(comb(5, j)) / 120 * g ** (4 - j) * h ** j * mabs(q + 5 + 4 * j, 5 - j, xi, s)
    rho += hg * h ** 4 / 120 * mom(q + 25, s)
    R1 = r + w * rho
    R2 = None
    for th in thetas:
        z = 1 - th
        b = mabs(q + 1, 1, xi, z) + a * mabs(q + 5, 1, xi, z) + e * mabs(q + 3, 1, xi, z) + hg * mom(q + 5, z) + g * g / 6 * mabs(q + 3, 3, xi, z)
        b = hi(b * iv.exp(-th * Y2 / 2))
        if R2 is None or b.b < R2.b:
            R2 = b
    om = omega(K, s0)
    g_low, m0 = lo(iv.sqrt(6 * c / (64 * L))), iv.sqrt(iv.pi / 2)
    R3 = (4 * hi(L * K ** 2 / 24) if q == 1 else iv.log(2 * K / s0)) * iv.exp(-om * L) / (g_low * m0)
    return hi(R1 + R2 + hi(R3)), om, Y2


def CL(q, xi, Kinv, c, kapinv):
    E, m = odd_product, q + 1
    r = (6 - kapinv) / 40 * (xi * E(4 + m) - E(6 + m)) - q * Kinv ** 2 / c * (xi * E(2 + m) - E(4 + m)) + (4 - kapinv) / 20 * E(4 + m)
    return r - 6 * c / 64 / 6 * (xi ** 3 * E(2 + m) - 3 * xi ** 2 * E(4 + m) + 3 * xi * E(6 + m) - E(8 + m))


def lemmas(q, K, L, s0, c, kapinv):
    g, a, hg, a6, h7g, e = coefficients(1 / K, L, c, kapinv)
    s = 1 - s0 ** 2 / 20
    t0 = 2 * s0 / K
    w = 1 + t0 ** 2 / 24 * (1 + I(4) / 100 * t0 ** 2)
    Y2, om = lo(L * c * s0 ** 2 / 6), omega(K, s0)
    m0, sg, sglo = iv.sqrt(iv.pi / 2), hi(iv.sqrt(L * K * K / 24)), lo(iv.sqrt(L * K * K * c / 24))
    if q == -1:
        d = ((K + 32) / 16) / sglo
        return lo(1 - w * (d * d * mom(2, s) + 2 * d * g * mom(4, s) + g * g * mom(6, s)) / 2 - iv.sqrt(2) * iv.exp(-Y2 / 4) - iv.pi ** 2 * sg * iv.exp(-om * L) / (2 * m0)).a
    d = I(11) / 20
    l3 = 1 - 3 * e - (d * d * mom(4, s) + 2 * d * g * mom(6, s) + g * g * mom(8, s)) / 2 - 2 * iv.sqrt(2) * iv.exp(-Y2 / 4) - 8 * sg ** 3 * iv.exp(-om * L) / m0
    T = iv.sqrt(2) * iv.exp(-Y2 / 4) + iv.pi * sg * iv.exp(-om * L) / m0
    dm = (3 * K + 7) / 16 / sglo
    far = iv.exp(-d * d / 2) + 2 * g / m0 + a * mom(4, s) + T
    near = 1 - (dm * dm * mom(2, s) + 2 * dm * g * mom(4, s) + g * g * mom(6, s)) / 2 - T
    return min(lo(l3).a, lo(near - far).a, lo(d - (3 * K + 31) / 16 / sglo).a)


def point(q, k, lam):
    "one k, all lambda' >= lambda: L times the margin increases in L if omega L > 5/2 and L c s0^2/24 > 1"
    K, kap = I(2 * k + 1), I(k * (k + 1) // 2)
    L, c, x0 = lam * K, 1 - 1 / K ** 2, 2 + q
    best = mpf(-9)
    for s0 in map(I, S0):
        out = [lemmas(q, K, L, s0, c, 1 / kap)]
        for sgn in (1, -1):
            dist = (1 + sgn * x0 / K) / (K * c)
            xi = x0 + sgn * dist
            r, om, _ = R(q, xi, K, L, s0, 1 / K, c, 1 / kap)
            out.append(((sgn * (sgn * dist + CL(q, xi, 1 / K, c, 1 / kap) / L) - r) * K * c).a)
            if not ((om * L).a > 2.5 and (L * c * s0 ** 2 / 24).a > 1):
                out.append(mpf(-7))
        best = max(best, min(out))
    return best


def uniform(q, k0, lam0):
    "all k >= k0 and all lambda >= lam0"
    K0, x0 = I(2 * k0 + 1), 2 + q
    L = lam0 * K0
    c0 = lo(1 - 1 / K0 ** 2)
    Kinv, c, kapinv = I([0, (1 / K0).b]), I([c0.a, 1]), I([0, (I(2) / (k0 * (k0 + 1))).b])
    best = mpf(-9)
    for s0 in map(I, S0):
        out = [lemmas(q, K0, L, s0, c0, I(0))]
        for sgn in (1, -1):
            width = ((1 + x0 / K0) / (K0 * c0)).b
            ends = [I(x0), I(x0) + sgn * I(width)]
            rs = [R(q, x, K0, L, s0, 1 / K0, c, kapinv, (I(3) / 4,)) for x in ends]      # one theta: convex in xi
            xi = I([min(x.a for x in ends), max(x.b for x in ends)])
            t = CL(q, xi, Kinv, c, kapinv) * c / lam0
            t = I([min(0, t.a), max(0, t.b)])
            out.append((1 + sgn * x0 * Kinv + sgn * t - K0 * I(max(r[0].b for r in rs))).a)
            if not ((rs[0][1] * L).a > 5 and (L * c0 * s0 ** 2 / 24).a > 1.5):
                out.append(mpf(-7))
        best = max(best, min(out))
    return best


def positive(x, what):
    if not x > 0:
        raise ArithmeticError(f"not proved: {what}")
    return x


for q, name, k0, l0, num in ((-1, "median", 60, 1, 18), (1, "mode", 200, 2, 64)):
    ms = [(positive(point(q, k, l0 + I(num) / k), (name, k)), k) for k in range(2, k0)]
    print(f"{name}, k = 2..{k0 - 1}, lambda >= {l0} + {num}/k: smallest margin {float(min(ms)[0]):.4f} at k = {min(ms)[1]}")
    print(f"{name}, all k >= {k0}, lambda >= {l0}: smallest margin {float(positive(uniform(q, k0, I(l0)), name)):.4f}", flush=True)
print("ALL INEQUALITIES CONFIRMED")

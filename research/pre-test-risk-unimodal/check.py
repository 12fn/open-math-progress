"""Checks for PROOF.md: the risk of the estimator after a preliminary test has one peak.
Standard Python, no packages. Section 1 uses fractions with exact error bounds, the other sections floating-point numbers.
Run: python3 check.py
Names: l = dimension, nu = degrees of freedom of the variance estimate (None: variance known), al = the constant a of the paper,
lam = distance, theta = lam^2/2. The laws are written with s = l/2, b = nu/2, y = l al/(l al + nu), or x = l al/2 for nu = None."""
from fractions import Fraction as F
from math import exp, lgamma, log, sqrt, pi, erf

N = 0


def ok(c, what):
    global N
    N += 1
    if not c:
        raise SystemExit("FAILED: " + what)


# ---------- 1. the sign of Delta_k = c_{k+1} - c_k, exact ----------
ONE = 1 << 90


def signs(l, nu, al, kmax):
    """Signs of T(k), k = 0..kmax-1. With m = s+k+1 and M = 2m: T/(2m) = L - R, L = S/m, S = 1 + q_1 + q_1 q_2 + ... with
    q_i = x/(m+i) or y (m+b+i-1)/(m+i). S is enclosed by integers: low is rounded down, high is rounded up and has the
    bound t/(1-q) for the rest, where q is the largest ratio that still comes."""
    if nu is None:
        X = F(l) * al                                  # 2x
        p0, p1 = X.numerator, X.denominator
    else:
        y = F(l) * al / (F(l) * al + nu)
        p0, p1 = y.numerator, y.denominator
    out, prev = [], None
    for k in range(kmax):
        M = l + 2 * k + 2
        R = F(4 * k * p1, p0) - 1 if nu is None else F(4 * k * p1, p0 * (M - 2 + nu)) - 1
        low = high = tl = th = ONE
        i = 0
        while True:
            for _ in range(8):
                i += 1
                num, den = (p0, p1 * (M + 2 * i)) if nu is None else (p0 * (M + nu + 2 * i - 2), p1 * (M + 2 * i))
                tl, th = tl * num // den, -(-th * num // den)
                low, high = low + tl, high + th
            q = F(num, den) if nu is None else max(F(num, den), F(p0, p1))
            if q < 1:
                lo, hi = 2 * F(low, ONE * M) - R, 2 * (F(high, ONE) + F(th, ONE) * q / (1 - q)) / M - R
                if lo > 0 or hi < 0:
                    out.append(1 if lo > 0 else -1)
                    break
                if hi - lo < F(1, 1 << 60):            # zero, or too small to decide
                    out.append(0)
                    break
    return out


cases = zeros = 0
for l in (1, 2, 3, 4, 5, 8, 13, 30):
    for nu in (1, 2, 3, 4, 7, 20, 60, None):
        for al in (F(1, 100), F(1, 4), F(1), F(2), F(5), F(12)):
            y = None if nu is None else F(l) * al / (F(l) * al + nu)
            if y is not None and y > F(95, 100):
                continue
            K = 12 + (int(l * al) if nu is None else int(3 * (l + nu) * y / (2 - y)))
            K = min(K, 150)
            sg = signs(l, nu, al, K)
            ok(sg[0] == 1 and sg[-1] == -1, f"ends {l} {nu} {al}")
            ok(sg == sorted(sg, reverse=True) and sg.count(0) <= 1, f"one change {l} {nu} {al}")
            zeros += sg.count(0)
            cases += 1
print(f"1. {cases} choices of (l, nu, a), 1 <= nu <= 60 and nu infinite: the differences c(k+1) - c(k) change sign exactly once, from + to -\n   (in {zeros} of them one difference is zero)", flush=True)


# ---------- the function h, floating point ----------
def coeff(l, nu, al, K):
    """a_k = P(chi2_{l+2k+2} <= l al V), k = -1..K, as a sum of the positive numbers d_i, and c_k, k = 0..K"""
    s = l / 2
    top = K + 60 + (int(4 * l * al) if nu is None else 0)
    if nu is not None:
        b, y = nu / 2, l * al / (l * al + nu)
        top += int(40 / -log(y))
        d = [exp((s + i) * log(y) + b * log(1 - y) + lgamma(s + i + b) - lgamma(s + i + 1) - lgamma(b)) for i in range(top)]
    else:
        x = l * al / 2
        d = [exp((s + i) * log(x) - x - lgamma(s + i + 1)) for i in range(top)]
    a, t = [0.0] * (K + 2), 0.0
    for i in range(top - 1, -1, -1):         # a_k = d_{k+1} + d_{k+2} + ...
        t += d[i]
        if i <= K + 1:
            a[i] = t                         # a[i] = a_{i-1}
    return [4 * k * a[k] - (l + 2 * k) * a[k + 1] for k in range(K + 1)]


def poisson(theta, K):
    return [exp(k * log(theta) - theta - lgamma(k + 1)) for k in range(K + 1)] if theta else [1.0] + [0.0] * K


def h(lam, c, l):
    return sum(p * q for p, q in zip(poisson(lam * lam / 2, len(c) - 1), c)) / l


def peak(c, l, top=12.0):
    lo, hi = 0.0, top
    for _ in range(60):
        u, v = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if h(u, c, l) < h(v, c, l):
            lo = u
        else:
            hi = v
    return lo, h(lo, c, l)


# ---------- 2. the formula h = (1/l) sum p_k c_k against the definition (3.8) of the paper ----------
Phi = lambda t: (1 + erf(t / sqrt(2))) / 2
phi = lambda t: exp(-t * t / 2) / sqrt(2 * pi)


def closed(lam, al):
    """formula (3.10) of the paper, l = 1 and known variance"""
    r = sqrt(al)
    return (lam**2 - 1) * (Phi(lam + r) - Phi(lam - r)) + (lam + r) * phi(lam + r) - (lam - r) * phi(lam - r)


def simpson(f, a, b, n):
    d = (b - a) / n
    return d / 3 * sum((1 if i in (0, n) else 4 if i % 2 else 2) * f(a + i * d) for i in range(n + 1))


def direct(lam, al, l, nu):
    """definition (3.8) by numerical integration; l = 1 or 3 (then W is 0 or twice an exponential variable)"""
    def given(v):
        g = l * al * v
        if l == 1:
            return closed(lam, g)
        r = sqrt(g)

        def inner(t):                         # t = U + lam, 0 <= W <= g - t^2, W has density exp(-w/2)/2
            w, e = g - t * t, lam * lam - (t - lam)**2
            q = exp(-w / 2) if w > 0 else 1.0
            return phi(t - lam) * (e * (1 - q) - (2 - (w + 2) * q))
        return simpson(inner, -r, r, 200) / 3
    if nu is None:
        return given(1.0)
    # V = z^2/nu, z has the density of the square root of a chi-square variable with nu degrees of freedom
    dens = lambda z: exp((nu - 1) * log(z) - z * z / 2 - (nu / 2 - 1) * log(2) - lgamma(nu / 2)) if z else (sqrt(2 / pi) if nu == 1 else 0.0)
    return simpson(lambda z: dens(z) * given(z * z / nu) if z else 0.0, 0.0, 9.0 + sqrt(nu), 400)


worst = 0.0
for l in (1, 3):
    for nu in (1, 2, 5, None):
        for al in (0.5, 2.0):
            c = coeff(l, nu, al, 150)
            for lam in (0.0, 0.7, 2.0, 3.5):
                worst = max(worst, abs(h(lam, c, l) - direct(lam, al, l, nu)))
ok(worst < 1e-6, "formula against definition")
print("2. formula h = sum p_k c_k / l against the definition by numerical integration, 64 values: largest difference below 0.000001")

# ---------- 3. Table 3 of the paper: h* = 1 + h(0) ----------
print("3. Table 3 of the paper (minimax regret), computed again: l, nu, a, h*")
for l, nu, A, H in ((1, 15, 1.887, .607), (1, None, 1.875, .599), (2, 60, 1.897, .442), (10, 60, 1.773, .158), (5, None, 1.813, .248),
                    (10, 15, 1.881, .203), (25, None, 1.610, .049)):
    lo, hi = 1.0, 3.0
    for _ in range(26):
        mid = (lo + hi) / 2
        c = coeff(l, nu, mid, 160)
        if peak(c, l)[1] < 1 + c[0] / l:
            lo = mid
        else:
            hi = mid
    v = peak(coeff(l, nu, lo, 160), l)[1]
    ok(abs(lo - A) < .0016 and abs(v - H) < .0011, f"Table 3 {l} {nu} {lo} {v}")
    print(f"   {l:2d} {'inf' if nu is None else nu:>4} {lo:.3f} {v:.3f}   printed {A:.3f} {H:.3f}")

# ---------- 4. the example of the README ----------
c = coeff(2, None, 2.0, 60)
print("4. example l = 2, known variance, a = 2: c(0), ..., c(5) =", " ".join(f"{t:.3f}" for t in c[:6]))
lam, v = peak(c, 2)
print(f"   h(0) = {h(0, c, 2):.3f}, peak {v:.3f} at lambda = {lam:.3f}")


def turns(f, top, n):
    v = [f(top * i / n) for i in range(n + 1)]
    s = [1 if q > p else -1 for p, q in zip(v, v[1:])]
    return sum(p != q for p, q in zip(s, s[1:]))


cnt = 0
for l in (1, 2, 5, 12):
    for nu in (1, 2, 6, 40, None):
        for al in (.2, 1.0, 2.0, 4.0):
            c = coeff(l, nu, al, 420)
            ok(turns(lambda t: h(t, c, l), 18.0, 90) == 1, f"turns {l} {nu} {al}")
            cnt += 1
print(f"   {cnt} curves h on a grid of 91 points: each rises and then falls")

# ---------- 5. what must fail ----------
two = lambda t: .98 * closed(t, 4.0) + .02 * closed(t, 100.0)
v = [two(t) for t in (0, 2.4, 4.4, 8.8, 14)]
print("5. V with only two values, l a V = 4 or 100 with probability 0.98 and 0.02, l = 1: h at 0, 2.4, 4.4, 8.8, 14 =", " ".join(f"{t:.3f}" for t in v))
planted = [v[0] < v[1] > v[2] < v[3] > v[4],                  # another law of V: two peaks
           signs(3, 5, F(2), 40) != [1] * 40,                 # "no change of sign" is wrong
           abs(h(2.0, [4 * (k + 1) * t for k, t in enumerate(coeff(3, 5, 2.0, 80))], 3) - direct(2.0, 2.0, 3, 5)) > .1,
           abs(peak(coeff(2, 60, 1.6, 160), 2)[1] - 1 - coeff(2, 60, 1.6, 160)[0] / 2) > .05]   # another a for Table 3
for t in planted:
    ok(t, "planted error not seen")
print(f"   {len(planted)} planted errors are caught")
print("ALL TESTS PASS")

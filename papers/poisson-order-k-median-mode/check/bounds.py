"""First program for the analytic part: the inequalities of Proposition 12 of the paper, in interval arithmetic (mpmath.iv).

The names follow the paper: K = 2k+1, L = lambda K, c = 1-1/K^2, kappa = (K^2-1)/8, x0 = 1 (median) or 3 (mode), q = -1 or +1,
sigma^2 = L K^2 c/24, xi = 16 d/(K c). Every number that is printed as a margin is a lower bound, rounded down by the interval arithmetic.
A margin that is not positive raises an error. No assert statements are used, so python -O changes nothing."""
from math import comb
from mpmath import iv

iv.prec = 80
I = iv.mpf
M0 = iv.sqrt(iv.pi / 2)
S0 = [I(x) / 20 for x in (24, 26, 28, 30, 32, 34, 36, 40)]     # values of s0 to try, 1.2 to 2
THETA = (4, 8, 15)                                             # weights for the odd absolute moments


class NotProved(Exception):
    pass


def require(condition, what):
    if not condition:
        raise NotProved(what)


def up(x):
    return I(x.b)


def low(x):
    return I(x.a)


def df(j):
    "(j-1)!! = E Z^j for even j"
    require(j % 2 == 0, "odd moment")
    r = 1
    for i in range(1, j, 2):
        r *= i
    return r


_cache = {}


def moment(j, rho):
    "M_j(rho) = (1/m0) int_0^oo y^j exp(-rho y^2/2) dy, j even"
    key = (j, rho.a, rho.b)
    if key not in _cache:
        _cache[key] = df(j) / rho ** (j // 2) / iv.sqrt(rho)
    return _cache[key]


def absmoment(j, p, xi, rho):
    "upper bound for (1/m0) int_0^oo y^j |xi-y^2|^p exp(-rho y^2/2) dy"
    if p % 2 == 0:
        return up(sum((comb(p, i) * xi ** (p - i) * (-1) ** i * moment(j + 2 * i, rho) for i in range(p + 1)), I(0)))
    one, two = absmoment(j, p - 1, xi, rho), absmoment(j, p + 1, xi, rho)
    return I(min(up((th * one + two / th) / 2).b for th in THETA))        # |x|^p <= (th |x|^(p-1) + |x|^(p+1)/th)/2


def bracket(terms, q, xi, rho):
    "terms (coefficient, i, p) stand for coefficient * y^i |xi-y^2|^p; returns an upper bound for their sum in < >_rho"
    return up(sum((up(a) * absmoment(i + q + 1, p, xi, rho) for a, i, p in terms), I(0)))


def times(A, B):
    return [(a * b, i + j, p + r) for a, i, p in A for b, j, r in B]


def omega(K, s0):
    "omega of Lemma 8; it increases with K"
    D = max((iv.sin(s0) / (K * iv.sin(s0 / K))).b, (1 / (K * iv.sin(2 * iv.pi / K))).b)
    return low((1 - I(D)) / 2)


def remainder(q, K, L, xi, s0, thetas=(I(1) / 2, I(3) / 4)):
    "upper bound for R = R1+R2+R3 of Lemma 8; it is convex in xi if there is only one theta"
    K, L, xi = I(K), I(L), I(xi)
    c = 1 - 1 / K ** 2
    g = iv.sqrt(I(6) / 64 / L)                    # upper bounds for g, a, h/g; exact e; upper bounds for a6 and h7/g
    g_low = g * iv.sqrt(c)
    a, H = I(3) / 20 / L, 1 / (5 * L)
    a6, H7 = I(3) / 140 / L ** 2 / c ** 3, I(3) / 140 / L ** 2 / c ** 4
    e = 1 / (L * K ** 2 * c)
    h = H * g
    tau = s0 ** 2 / 20
    t0 = 2 * s0 / K
    w = 1 + t0 ** 2 / 24 * (1 + t0 ** 2 / 25)
    Y2 = L * c * s0 ** 2 / 6
    require(a6 * Y2 < a * (1 - 4 / (3 * (K ** 2 - 1))), "a6 Y^2 < a")       # a = (3/(20 L)) (1 - 1/(6 kappa))
    one = [(a6, 6, 1), (a * a / 2, 8, 1), (e * e, 4, 1), (a * e * w, 6, 1)]
    two = times([(H, 4, 0), (g * g / 6, 2, 3)], [(a * w, 4, 0), (e * w, 2, 0)])
    rho = [(H7, 6, 0), (H * g * g / 2, 6, 2), (H * g * h / 2, 10, 1), (H * h * h / 6, 14, 0)]
    rho += [(g ** 4 / 120 * comb(5, i) * H ** i, 4 + 4 * i, 5 - i) for i in range(6)]
    R1 = bracket(one + two + [(w * x, i, p) for x, i, p in rho], q, xi, 1 - tau)
    poly = [(I(1), 0, 1), (a, 4, 1), (e, 2, 1), (H, 4, 0), (g * g / 6, 2, 3)]
    R2 = min((up(iv.exp(-th * Y2 / 2) * bracket(poly, q, xi, 1 - th)) for th in thetas), key=lambda x: x.b)
    tail = 4 * (L * K ** 2 / 24) if q == 1 else iv.ln(2 * K / s0)
    R3 = up(tail / (g_low * M0) * iv.exp(-omega(K, s0) * L))
    return up(R1 + R2 + R3)


def C(q, xi, inv_kappa, c, inv_K2):
    "C(xi) = L (F(xi) - (xi-x0)), a polynomial"
    def E(i, p):
        return sum((comb(p, j) * xi ** (p - j) * (-1) ** j * df(i + 2 * j + q + 1) for j in range(p + 1)), I(0))
    return (6 - inv_kappa) / 40 * E(4, 1) - q * inv_K2 / c * E(2, 1) + (4 - inv_kappa) / 20 * df(5 + q) - c / 64 * E(2, 3)


def sign_margin(q, k, lam, s0):
    "the smaller one of the two margins of (5), times K c, for this k and all larger lambda"
    K = I(2 * k + 1)
    c, x0, L = 1 - 1 / K ** 2, 2 + q, lam * K
    out = []
    for s in (1, -1):
        dist = (1 + s * x0 / K) / (K * c)
        xi = x0 + s * dist
        good = min((s * C(q, xi, 8 / (K ** 2 - 1), c, 1 / K ** 2)).a, 0)
        out.append(((dist + I(good) / L - remainder(q, K, L, xi, s0)) * K * c).a)
    return min(out)


def sign_margin_uniform(q, k, lam, s0):
    "the same for all k' >= k and all lambda' >= lam at once"
    K = I(2 * k + 1)
    c0, x0, L = 1 - 1 / K ** 2, 2 + q, lam * K
    c, inv_kappa, inv_K2 = I([c0.a, 1]), I([0, (8 / (K ** 2 - 1)).b]), I([0, (1 / K ** 2).b])
    far = ((1 + x0 / K) / (K * c0)).b
    out = []
    for s in (1, -1):
        good = min((s * C(q, x0 + s * I([0, far]), inv_kappa, c, inv_K2)).a, 0)
        R = max(remainder(q, K, L, x, s0, (I(3) / 4,)).b for x in (I(x0), x0 + s * I(far)))      # one theta: convex in xi
        lead = I(1) if s == 1 else 1 - x0 / K
        out.append((lead + I(good) / lam - K * I(R)).a)
    return min(out)


def other_margins(q, k, lam, s0):
    """Lemma 9, and for the mode Lemma 10, with |d| <= delta sigma. Returns the smallest of the left sides.
    They improve if K or L grows, as long as omega L > 9/2."""
    K = I(2 * k + 1)
    c, L = 1 - 1 / K ** 2, lam * K
    g = iv.sqrt(I(6) / 64 / L)
    rho = 1 - s0 ** 2 / 20
    Y2 = L * c * s0 ** 2 / 6
    om = omega(K, s0)
    sigma, sigma_low = K * iv.sqrt(L / 24), K * iv.sqrt(L * c / 24)
    end = iv.exp(-Y2 / 4)
    if q == -1:
        d1 = (K + 32) / 16 / sigma_low                 # covers all offsets up to K/16 + 2
        t0 = 2 * s0 / K
        w = 1 + t0 ** 2 / 24 * (1 + t0 ** 2 / 25)
        quad = d1 ** 2 * moment(2, rho) + 2 * d1 * g * moment(4, rho) + g * g * moment(6, rho)
        return (1 - w * quad / 2 - iv.sqrt(I(2)) * end - iv.pi ** 2 * sigma / (2 * M0) * iv.exp(-om * L)).a
    d1 = I(11) / 20
    e = 1 / (L * K ** 2 * c)
    quad = d1 ** 2 * moment(4, rho) + 2 * d1 * g * moment(6, rho) + g * g * moment(8, rho)
    lemma3 = 1 - 3 * e - quad / 2 - 2 * iv.sqrt(I(2)) * end - 8 * sigma ** 3 / M0 * iv.exp(-om * L)
    T = iv.sqrt(I(2)) * end + iv.pi * sigma / M0 * iv.exp(-om * L)
    dm = (3 * K + 7) / 16 / sigma_low
    far = iv.exp(-d1 ** 2 / 2) + 2 * g / M0 + I(3) / 20 / L * moment(4, rho) + T
    near = 1 - (dm ** 2 * moment(2, rho) + 2 * dm * g * moment(4, rho) + g * g * moment(6, rho)) / 2 - T
    room = d1 - (3 * K + 31) / 16 / sigma_low          # the offsets used all lie in the range of Lemma 9
    return min(lemma3.a, (near - far).a, room.a)


def decay(k, lam, s0):
    "omega L - 9/2 and L c s0^2/24 - 1: then the exponentially small terms decrease in K and L"
    K = I(2 * k + 1)
    L = lam * K
    return min((omega(K, s0) * L - I(9) / 2).a, (L * (1 - 1 / K ** 2) * s0 ** 2 / 24 - 1).a)


def decay_single(q, k, lam, s0):
    "for a fixed K the powers of L are lower: L^(3/2) for the mode, L^(1/2) for the median"
    K = I(2 * k + 1)
    return (omega(K, s0) * lam * K - (I(3) / 2 if q == 1 else I(1) / 2)).a

"""First program for Proposition 9: the regions A, MID and B, for all n >= n0 at once. Interval arithmetic of mpmath, 80 bits, over cells in x.
W and mu are the bounds of Lemma 7. For terms k <= M0 = floor(eps n0) the worst case is n = n0. Beyond that k^2/n <= eps k and a geometric series."""
from fractions import Fraction as Q
from mpmath import iv, mp

iv.prec = mp.prec = 80


def need(ok, what):
    if not ok:
        raise SystemExit("NOT VERIFIED: " + what)


def I(z):
    z = Q(z) if isinstance(z, str) else z
    return iv.mpf(z.numerator) / z.denominator if isinstance(z, Q) else iv.mpf(z)


def low(z):
    return iv.mpf(z.a)


def high(z):
    return iv.mpf(z.b)


fact = [I(1)]
for k in range(1, 400):
    fact.append(fact[-1] * k)


def B(x, k):                               # Borel weight, decreasing in x for x >= 1
    return iv.exp(-x * k) * (x * k) ** (k - 1) / fact[k]


def beta(xb, M0):
    return low(sum((B(xb, k) for k in range(1, M0 + 1)), I(0)))


def W(xa, xb, c, s, n0, eps, M0, extra=False):
    """upper bound, for all n >= n0 and x in [xa,xb], of y^s times the sum over k <= eps n of B_x(k) exp((c x k^2 - k(k-1)/2)/n),
    with the factor (k-1)/(n-2) if extra"""
    r = I(0)
    for k in range(1, M0 + 1):
        need(c * k * k >= s, "exponent")   # and c x >= 1/2, so the exponent is not negative
        r += B(xa, k) * iv.exp(((I(c) * k * k - I(s)) * xb - I(k * (k - 1)) / 2) / n0) * (I(k - 1) / (n0 - 2) if extra else 1)
    q = xa * iv.exp(1 - xa) * iv.exp((I(c) * xb - I(1) / 2) * eps)               # Stirling: B_x(k) <= (x e^(1-x))^k / (x sqrt(2 pi) k^(3/2))
    need(q.b < 1, "tail")
    k = M0 + 1
    t = iv.exp(eps / 2) * q ** k / (xa * iv.sqrt(2 * iv.pi) * I(k) ** (I(3) / 2)) / (1 - q)
    return high(r + (t * eps * n0 / (n0 - 2) if extra else t))


def psi(xa, a, b, parts):
    """lower bound of the relative entropy KL(u || 1-exp(-xu)) for u in [a,b], x >= xa"""
    best = None
    for i in range(parts):
        u, v = low(a + (b - a) * i / parts), high(a + (b - a) * (i + 1) / parts)
        q = 1 - iv.exp(-xa * u)
        need(v.b < q.a, "u < 1-exp(-xu)")
        z = low(v * iv.log(v / q) + (1 - v) * iv.log((1 - v) / (1 - q)))
        best = z if best is None or z.a < best.a else best
    return best


def mu(xa, n0, eps, top, blocks=24):
    """upper bound of the sum of P(K=k) over eps n < k <= top n, for all n >= n0"""
    r, h = I(0), (top - eps) / blocks
    for i in range(blocks):
        p = psi(xa, eps + h * i, eps + h * (i + 1), 12)
        need((p * (n0 - 1)).a > 1.01, "decreasing in n")
        r += (high(h) * n0 + 1) * iv.exp(-(n0 - 1) * p)
    return high(r)


def region_B(xa, xb, n0, eps):
    M0, eps = int(eps * n0), I(eps)
    y, b, h = low(iv.exp(-xb / n0)), beta(xb, M0), Q(3, 2)
    m, w = mu(xa, n0, eps, I(1) / 2), W(xa, xb, h, h, n0, eps, M0)
    return 12 - 3 * b / y ** 2 - (8 * W(xa, xb, Q(2), Q(5, 3), n0, eps, M0) ** 3 + 24 * W(xa, xb, h, h, n0, eps, M0, True) * w + 24 * w * m + 12 * m * m) / b ** 3


def region_MID(xa, xb, n0, eps, c=I("0.9")):
    M0, eps = int(eps * n0), I(eps)
    y, b, w = low(iv.exp(-xb / n0)), beta(xb, M0), W(xa, xb, Q(3, 2), Q(0), n0, eps, M0)
    m = mu(xa, n0, eps, high(1 - c / xb))
    f, P, phi = 2 * b - w * w, w * w + 2 * m, 1 - (xb / n0) / (1 - c)
    need(f.a > 0 and (4 * y - 6 + 3 * phi).a > 0, "f and its factor positive")
    return 4 * y - 6 + 3 * phi - 4 * (1 - f) * P / (f * f)


def region_A(x, n0, eps):
    M0, eps = int(eps * n0), I(eps)
    w = W(x, x, Q(3, 2), Q(0), n0, eps, M0)
    return 2 * beta(x, M0) - w * w - 2 + 4 * low(iv.exp(-x / n0)) / 3


TABLE = [("MID", "1.44", "1.6", 5000, "0.035"), ("MID", "1.6", "1.9", 3000, "0.04"), ("B", "1.9", "2.2", 1000, "0.04"), ("B", "2.2", "2.5", 500, "0.05"),
         ("B", "2.5", "3", 300, "0.07"), ("B", "3", "3.5", 200, "0.09"), ("B", "3.5", "7", 120, "0.12")]

if __name__ == "__main__":
    v = region_A(I("1.44"), 3000, Q("0.03")).a
    need(v > 0, "region A")
    print("A    x = 1.44           n >= 3000   margin %.3f" % float(v))
    for name, a, b, n0, eps in TABLE:
        a, b, step, worst = Q(a), Q(b), Q(1, 100), None
        N = int((b - a) / step + Q(1, 2))
        for i in range(N):
            v = {"B": region_B, "MID": region_MID}[name](I(a + (b - a) * i / N), I(a + (b - a) * (i + 1) / N), n0, Q(eps)).a
            need(v > 0, name + " at x = %.3f" % float(a + i * step))
            worst = v if worst is None else min(worst, v)
        print("%-4s %-4s <= x <= %-4s  n >= %-5d  eps %s  cells %d  least margin %.3f" % (name, float(a), float(b), n0, float(Q(eps)), N, float(worst)), flush=True)
    print("ALL REGIONS VERIFIED")

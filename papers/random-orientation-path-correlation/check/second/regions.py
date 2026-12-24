"""Second program for Proposition 9: the regions A, MID and B, for all n >= n0 at once.
New code from the formulas of the paper, by an AI session that had read the first program. Only the standard library: decimal numbers with 40 digits, every operation
rounded down or up. decimal rounds exp and ln correctly, but to the nearest number, so they are moved one unit further.

It differs from ../regions.py in the arithmetic, in the bound for the tail of the sums W (the ratio of consecutive terms instead of
Stirling's formula), in the bound for psi (a slope instead of monotone parts), in the blocks for mu, and in the cells."""
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as Q

dn, up = Context(prec=40, rounding=ROUND_FLOOR), Context(prec=40, rounding=ROUND_CEILING)


def need(ok, what):
    if not ok:
        raise SystemExit("NOT VERIFIED: " + what)


class I:
    """interval [a, b]"""
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        if b is not None:
            self.a, self.b = a, b
        else:
            a = Q(a)
            self.a, self.b = dn.divide(D(a.numerator), D(a.denominator)), up.divide(D(a.numerator), D(a.denominator))

    def __add__(s, o):
        o = iv(o)
        return I(dn.add(s.a, o.a), up.add(s.b, o.b))
    __radd__ = __add__

    def __neg__(s):
        return I(s.b.copy_negate(), s.a.copy_negate())

    def __sub__(s, o):
        return s + -iv(o)

    def __rsub__(s, o):
        return iv(o) + -s

    def __mul__(s, o):
        o = iv(o)
        c = [(x, y) for x in (s.a, s.b) for y in (o.a, o.b)]
        return I(min(dn.multiply(*z) for z in c), max(up.multiply(*z) for z in c))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = iv(o)
        need(o.a > 0, "positive divisor")
        return s * I(dn.divide(D(1), o.b), up.divide(D(1), o.a))

    def __rtruediv__(s, o):
        return iv(o) / s

    def __pow__(s, k):
        r = iv(1)
        for _ in range(k):
            r = r * s
        return r


def iv(z):
    return z if isinstance(z, I) else I(z)


def exp(z):
    z = iv(z)
    return I(dn.next_minus(dn.exp(z.a)), up.next_plus(up.exp(z.b)))


def ln(z):
    z = iv(z)
    need(z.a > 0, "logarithm")
    return I(dn.next_minus(dn.ln(z.a)), up.next_plus(up.ln(z.b)))


def low(z):
    return I(z.a, z.a)


def high(z):
    return I(z.b, z.b)


coef = [None, iv(1)]                      # k^(k-1)/k!


def borel(x, k):                          # B_x(k) = e^(-xk) (xk)^(k-1)/k!
    while len(coef) <= k:
        j = len(coef)
        c = Q(1)
        for i in range(1, j + 1):
            c = c * j / i
        coef.append(iv(c / j))
    return coef[k] * exp(ln(x) * (k - 1) - x * k)


class Cell:
    """x in [xa, xb], all n >= n0, M = floor(eps n)"""

    def __init__(self, xa, xb, n0, eps):
        need(xa >= 1 and eps * n0 >= 1 and eps <= Q(1, 2), "range")
        self.xa, self.xb, self.n0, self.eps, self.M0 = iv(xa), iv(xb), n0, eps, int(eps * n0)
        self.y = exp(-iv(xb) / n0)                                             # y >= this for all n >= n0
        self.beta = low(sum((borel(self.xb, k) for k in range(1, self.M0 + 1)), iv(0)))   # B_x(k) decreases in x >= 1
        self.head = [None] + [high(borel(self.xa, k)) for k in range(1, self.M0 + 2)]

    def W(self, c, s, extra=False):
        """at least y^s times the sum over k <= M of B_x(k) exp((c x k^2 - k(k-1)/2)/n), with the factor (k-1)/(n-2) if extra"""
        r = iv(0)
        for k in range(1, self.M0 + 1):
            e = self.xb * (c * k * k - s) - Q(k * (k - 1), 2)
            need(e.a >= -D("1e-30"), "exponent not negative, so n = n0 is the worst case")
            t = self.head[k] * exp(I(e.b, e.b).__truediv__(self.n0) if e.b > 0 else iv(0))
            r += t * Q(k - 1, self.n0 - 2) if extra else t
        # tail: k^2/n <= eps k, and B_x(k+1) <= x e^(1-x) B_x(k)
        grow = exp((self.xb * c - Q(1, 2)) * self.eps)
        q = self.xa * exp(1 - self.xa) * grow
        if not q.b < 1:
            return None
        k = self.M0 + 1
        t = self.head[k] * exp((self.xb * c - Q(1, 2)) * self.eps * k + self.eps / 2) / (1 - q)
        return high(r + t * (self.eps * Q(self.n0, self.n0 - 2)) if extra else r + t)

    def mu(self, top, blocks=30, parts=5):
        """at least the sum of P(K = k) over eps n < k <= top n, for all n >= n0.
        psi(u) = u ln u + (1-u) ln(1-u) + x u(1-u) - u ln(1-exp(-xu)) increases with x, so x = xa.  On [u,v] it is at least psi(u) + min(0,s)(v-u),
        where s bounds psi' = ln(u/(1-exp(-xu))) - ln(1-u) + x(1-2u) - xu/(exp(xu)-1) from below: all terms but the third increase with u"""
        x, eps = self.xa, self.eps
        need(top < 1 and iv(top).b < (1 - exp(-x * top)).a, "k/n < 1 - exp(-xk/n) up to the end")   # then below as well: concave
        h = (top - eps) / blocks
        r = iv(0)
        for i in range(blocks):
            p = None
            for j in range(parts):
                u, v = eps + h * i + h * j / parts, eps + h * i + h * (j + 1) / parts
                E, lu, l1 = exp(-x * u), ln(u), ln(1 - u)
                l2 = ln(1 - E)
                s = (lu - l2 - l1 + x * (1 - 2 * v) - x * u * E / (1 - E)).a
                z = u * lu + (1 - u) * l1 + x * (u * (1 - u)) - u * l2
                z = (z + I(s, s) * (v - u)).a if s < 0 else z.a
                p = z if p is None else min(p, z)
            p = I(p, p)
            if not (p * (self.n0 - 1)).a > 1:
                return None
            r += (iv(h) * self.n0 + 1) * exp(-p * (self.n0 - 1))                 # (hn+1) exp(-(n-1)p) decreases in n
        return high(r)

    def B(self):
        w2, w, we, m = self.W(Q(2), Q(5, 3)), self.W(Q(3, 2), Q(3, 2)), self.W(Q(3, 2), Q(3, 2), True), self.mu(Q(1, 2))
        if None in (w2, w, we, m):
            return None
        y, b = self.y, self.beta
        return (12 - 3 * b / y ** 2 - (8 * w2 ** 3 + 24 * w * we + 24 * w * m + 12 * m * m) / b ** 3).a

    def MID(self, c, xb):
        w, m = self.W(Q(3, 2), Q(0)), self.mu(1 - c / xb)
        if None in (w, m):
            return None
        f, P, phi = 2 * self.beta - w * w, w * w + 2 * m, 1 - self.xb / self.n0 / (1 - c)
        need(f.a > 0 and (4 * self.y - 6 + 3 * phi).a > 0, "f and its factor positive")
        f = low(f)
        return (4 * self.y - 6 + 3 * phi - 4 * (1 - f) * P / (f * f)).a

    def A(self):
        w = self.W(Q(3, 2), Q(0))
        return (2 * self.beta - w * w - 2 + 4 * self.y / 3).a


def show(d):
    return "%.3f" % float(d)


# region, x from, x to, n0, eps, cells per unit of x
TABLE = [("MID", "1.44", "1.6", 5000, "0.035", 125), ("MID", "1.6", "1.9", 3000, "0.04", 125), ("B", "1.9", "2.2", 1000, "0.04", 100), ("B", "2.2", "2.5", 500, "0.05", 100),
         ("B", "2.5", "3", 300, "0.07", 80), ("B", "3", "3.5", 200, "0.09", 80), ("B", "3.5", "7", 120, "0.12", 80)]

if __name__ == "__main__":
    v = Cell(Q("1.44"), Q("1.44"), 3000, Q("0.03")).A()
    need(v > 0, "region A")
    print("A    x = 1.44           n >= 3000   margin", show(v))
    for name, a, b, n0, eps, per in TABLE:
        a, b, eps = Q(a), Q(b), Q(eps)
        N = int((b - a) * per + Q(1, 2))
        worst = None
        for i in range(N):
            xa, xb = a + (b - a) * i / N, a + (b - a) * (i + 1) / N
            cell = Cell(xa, xb, n0, eps)
            v = cell.B() if name == "B" else cell.MID(Q(9, 10), xb)
            need(v is not None and v > 0, "%s at x = %.4f: %s" % (name, float(xa), v))
            worst = v if worst is None else min(worst, v)
        print("%-4s %-4s <= x <= %-4s  n >= %-5d  eps %s  cells %d  least margin %s" % (name, float(a), float(b), n0, float(eps), N, show(worst)), flush=True)
    print("ALL REGIONS VERIFIED")

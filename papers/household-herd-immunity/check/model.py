"""The household model, computed from its definition. Standard library only.
phi is a function k -> E exp(-lambda_L k T) with phi(0) = 1. All sums are finite; with fractions they are exact."""
from decimal import Decimal, getcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb

getcontext().prec = 50


class TwoPoint:
    """T has two values. An infected person misses another given person with chance b1 (probability w) or b2 (probability 1-w)."""

    def __init__(self, w, b1, b2):
        self.w, self.b1, self.b2 = w, b1, b2
        self.final = lru_cache(None)(self._final)

    def phi(self, k):
        return self.w * self.b1 ** k + (1 - self.w) * self.b2 ** k

    def stronger(self, m):
        """The same infectious period with m times the local rate."""
        return TwoPoint(self.w, self.b1 ** m, self.b2 ** m)

    def tilted(self, k):
        """The law of the infectious period t gets the additional density exp(-rate k t) / phi(k)."""
        return TwoPoint(self.w * self.b1 ** k / self.phi(k), self.b1, self.b2)

    def _final(self, s, i):
        """Law of the number of survivors: s susceptible persons, i persons just infected; one generation after the other."""
        if i == 0 or s == 0:
            return {s: F(1)}
        out = {}
        for h in range(i + 1):
            p = comb(i, h) * self.w ** h * (1 - self.w) ** (i - h)
            miss = self.b1 ** h * self.b2 ** (i - h)
            for r in range(s + 1):
                pr = p * comb(s, r) * miss ** r * (1 - miss) ** (s - r)
                if pr:
                    for k, v in (self.final(r, s - r) if r < s else {s: F(1)}).items():
                        out[k] = out.get(k, 0) + pr * v
        return out

    def mu(self, s):
        """Mean size, with the first case, of an outbreak started by one case among s persons."""
        return s - sum(k * v for k, v in self.final(s - 1, 1).items()) if s else F(0)

    def survivors(self, n, pi):
        """Law of S: everybody escapes infection from outside with probability pi."""
        out = {}
        for i in range(n + 1):
            for k, v in self.final(n - i, i).items():
                out[k] = out.get(k, 0) + comb(n, i) * (1 - pi) ** i * pi ** (n - i) * v
        return out


def a_list(phi, n):
    """a_1..a_n from (7): the chance that everybody in a household of k persons can reach a given one. a[0] is not used."""
    a = [0] * (n + 1)
    for m in range(1, n + 1):
        a[m] = 1 - sum(comb(m - 1, k - 1) * a[k] * phi(k) ** (m - k) for k in range(1, m))
    return a


def mu_list(phi, n):
    """mu_0..mu_n from (8)."""
    a = a_list(phi, n)
    return [0] + [sum(k * k * a[k] * comb(s, k) * phi(k) ** (s - k) for k in range(1, s + 1)) / s for s in range(1, n + 1)]


def weights(phi, n):
    a = a_list(phi, n)
    return [0] + [k * a[k] * comb(n, k) for k in range(1, n + 1)]


def after_epidemic(w, phi, n, pi):
    """(E S, E S mu_S) for the first epidemic."""
    t = [w[k] * phi(k) ** (n - k) * pi ** k for k in range(n + 1)]
    return sum(t), sum(k * x for k, x in enumerate(t))


def after_vaccination(w, phi, n, q):
    """E B mu_B, B binomial(n, q)."""
    return sum(k * w[k] * q ** k * (1 - q + q * phi(k)) ** (n - k) for k in range(1, n + 1))


def bisect(f, lo, hi, rounds=110):
    """A zero of f between lo and hi, if f(lo) < 0 < f(hi)."""
    for _ in range(rounds):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if f(m) < 0 else (lo, m)
    return (lo + hi) / 2


def levels(phi, n, c):
    """(disease-induced level, vaccine-induced level); c = lambda_G E T; c mu_n > 1 is needed."""
    w = weights(phi, n)
    one, zero = Decimal(1), Decimal(0)
    pi = bisect(lambda x: c * after_epidemic(w, phi, n, x)[1] - n, zero, one)
    q = bisect(lambda x: c * after_vaccination(w, phi, n, x) - n, zero, one)
    return 1 - after_epidemic(w, phi, n, pi)[0] / n, 1 - q


def final_law(phi, n, pi):
    """Law of the number of survivors S from the triangular system E C(S,k) phi_k^(S-k) = C(n,k) phi_k^(n-k) pi^k."""
    p = [0] * (n + 1)
    for k in range(n, -1, -1):
        p[k] = comb(n, k) * phi(k) ** (n - k) * pi ** k - sum(p[s] * comb(s, k) * phi(k) ** (s - k) for s in range(k + 1, n + 1))
    return p


def star_level(laplace, lam, n, c):
    """(alpha*, level) if contacts outside are replaced by contacts inside during the first epidemic, as in the thesis.
    laplace(x) = E exp(-x T) with E T = 1, lam = lambda_L, c = lambda_G. If there are several alpha*, one of them is found."""
    mu = mu_list(lambda k: laplace(lam * k), n)

    def run(alpha):
        rate = lam + c * (1 - alpha) / (n - 1)
        psi = lambda k: laplace(rate * k)
        w = weights(psi, n)
        if alpha * after_epidemic(w, psi, n, Decimal(1))[1] * c / n <= 1:
            return 0, c * mu[n]                               # no large first epidemic
        z = lambda t: 1 - after_epidemic(w, psi, n, (-t).exp())[0] / n
        t = bisect(lambda t: t - alpha * c * z(t), Decimal("1e-15"), c + 1, 80)
        return z(t), c / n * sum(k * mu[k] * p for k, p in enumerate(final_law(psi, n, (-t).exp())))

    alpha = bisect(lambda x: 1 - run(x)[1], Decimal(0), Decimal(1), 80)
    return alpha, run(alpha)[0]


def exponential(lam):
    return lambda k: 1 / (1 + Decimal(lam) * k)


def constant(lam):
    return lambda k: (-Decimal(lam) * k).exp()

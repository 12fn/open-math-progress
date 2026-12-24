"""The functions of the paper with 45 digits (module decimal), from formulas that iv.h does not use.
psi by its alternating series or by a continued fraction for the tail, L and G from logarithms of the two tails."""
from decimal import Decimal as D, getcontext
from functools import lru_cache

getcontext().prec = 45
PI = D("3.14159265358979323846264338327950288419716939937510")
ROOT = (2 * PI).sqrt()
LN2 = D(2).ln()


def phi(s):
    return (-s * s / 2).exp() / ROOT


@lru_cache(None)
def tail(s):
    """Phi(-s) for s >= 0."""
    if s < 4:
        getcontext().prec = 60
        t, total, n = s, s, 0
        while abs(t) > D(10) ** -58:
            n += 1
            t = -t * s * s / (2 * n)
            total += t / (2 * n + 1)
        r = D(1) / 2 - total / ROOT
        getcontext().prec = 45
        return +r
    f = s
    for n in range(700, 0, -1):
        f = s + n / f
    return phi(s) / f


def psi(s):
    return D(1) / 2 - tail(s) if s >= 0 else tail(-s) - D(1) / 2


def h(q):
    return -q * q.ln() - (1 - q) * (1 - q).ln()


def L(s):
    return ((1 - tail(s)) / tail(s)).ln() if s >= 0 else -L(-s)


def G(s):
    q = tail(abs(s))
    return LN2 + q * q.ln() + (1 - q) * (1 - q).ln()


def dG2(s):
    """G''(s) = -s phi L + phi^2/(Phi(s) Phi(-s))"""
    q = tail(abs(s))
    return -s * phi(s) * L(s) + phi(s) ** 2 / (q * (1 - q))


def g(p):
    return G(p.sqrt())


def kappa(p):
    r = p.sqrt()
    return L(r) * phi(r) / (2 * r)


def mu(p):
    r = p.sqrt()
    return psi(r) * ROOT / r


def nu(p):
    return (mu(p) - (-p / 2).exp()) / (2 * p)


def dkappa(p):
    """derivative of kappa, from G'' = 2 kappa + 4 p kappa'"""
    return (dG2(p.sqrt()) - 2 * kappa(p)) / (4 * p)


def a0(p):
    return PI * kappa(p) / mu(p) ** 2


def lemma4(v):
    """the constant B*(v)"""
    return (g(v) / kappa(v) - v) / (1 / mu(v) - 1) ** 2

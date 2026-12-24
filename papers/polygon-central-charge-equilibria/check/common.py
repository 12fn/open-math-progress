"""Formulas shared by steps.py and thresholds.py, written as in Section 2 of the paper: t = log r, g_j = 2 cosh t - 2 z_j."""
from mpmath import cos, cosh, exp, fsum, log, mpf, pi, sin, sinh


def angles(n, theta):
    return [theta - 2 * pi * j / n for j in range(n)]


def side(n):
    "The angle of a side ray"
    return pi / n


def W(n, b, t, theta):
    return fsum((2 * cosh(t) - 2 * cos(a)) ** (-b) for a in angles(n, theta))


def Wt(n, b, t, theta):
    return -2 * b * sinh(t) * fsum((2 * cosh(t) - 2 * cos(a)) ** (-b - 1) for a in angles(n, theta))


def A(n, b, t, theta):
    return fsum(cos(a) * (2 * cosh(t) - 2 * cos(a)) ** (-b - 1) for a in angles(n, theta))


def Wthth(n, b, t, theta):
    return fsum(
        4 * b * (b + 1) * sin(a) ** 2 * (2 * cosh(t) - 2 * cos(a)) ** (-b - 2)
        - 2 * b * cos(a) * (2 * cosh(t) - 2 * cos(a)) ** (-b - 1)
        for a in angles(n, theta)
    )


def N(n, b, t, theta):
    "The bracket"
    return 4 * b * b * A(n, b, t, theta) - Wthth(n, b, t, theta)


def Q(n, b, r, theta):
    "Straight from the forces: r^(2b+1) sum (z_j - r) / d_j^(b+1)"
    zs = [cos(a) for a in angles(n, theta)]
    return r ** (2 * b + 1) * fsum((z - r) * (1 + r * r - 2 * r * z) ** (-b - 1) for z in zs)


def E(n, b, r, theta):
    zs = [cos(a) for a in angles(n, theta)]
    return fsum((1 - r * z) * (1 + r * r - 2 * r * z) ** (-b - 1) for z in zs)


def turning(n, b, steps):
    "t < 0 with N = 0 on the side ray, by bisection. The sign change is checked at both ends."
    th = side(n)
    lo, hi = mpf(-40), log(cos(th))
    if n >= 40:
        lo = mpf(-4)
    assert N(n, b, lo, th) > 0 > N(n, b, hi, th)
    for _ in range(steps):
        m = (lo + hi) / 2
        if N(n, b, m, th) > 0:
            lo = m
        else:
            hi = m
    return lo


def thresholds(n, b, steps=70):
    r = exp(turning(n, b, steps))
    return r, Q(n, b, r, side(n)), E(n, b, r, side(n))

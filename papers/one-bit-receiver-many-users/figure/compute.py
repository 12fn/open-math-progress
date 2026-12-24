"""Computes data.json for figure.py: double precision, laws with two atoms only. Numerical values, no proof. About 90 seconds.
  rate[K]       [total power P, best rate of K equal users in bits / P] (least concave majorant of F_K); K = 0 stands for K -> infinity
  critical      [total power P, least real number K for which the majorant of F_K at P is larger than g(P)]
The second item uses that g is concave: the majorant of F_K at P is larger than g(P) if and only if F_K lies somewhere above the
tangent of g at P."""
import json
import os
from math import erf, erfc, exp, isfinite, log, log1p, pi, sqrt

LN2 = log(2)


def gx(x):
    """ln 2 - h(1/2 + x/2)"""
    x = abs(x)
    if x < .12:
        y = x * x
        s, p = 0., y
        for j in range(1, 12):
            s += p / (2 * j * (2 * j - 1))
            p *= y
        return s
    return .5 * ((1 + x) * log1p(x) + (1 - x) * log1p(-x)) if x < 1 else LN2


def G(s):
    s = abs(s)
    if s > 5:
        q = .5 * erfc(s / sqrt(2))
        return LN2 + (q * log(q) if q > 0 else 0) + (1 - q) * log1p(-q)
    return gx(erf(s / sqrt(2)))


def J(m, var, y):
    """I(S;Y) for mean -m, variance var and atoms at -m - sd x, -m + sd / x, x = e^y"""
    sd, x = sqrt(var), exp(y)
    a, b, pb = -m - sd * x, -m + sd / x, x * x / (1 + x * x)
    pa = 1 - pb
    return pa * G(a) + pb * G(b) - gx(pa * erf(a / sqrt(2)) + pb * erf(b / sqrt(2)))


def golden(f, lo, hi, n=36):
    r = .6180339887498949
    c, d = hi - r * (hi - lo), lo + r * (hi - lo)
    fc, fd = f(c), f(d)
    for _ in range(n):
        if fc > fd:
            hi, d, fd = d, c, fc
            c = hi - r * (hi - lo)
            fc = f(c)
        else:
            lo, c, fc = c, d, fd
            d = lo + r * (hi - lo)
            fd = f(d)
    return (lo + hi) / 2


YS = [-9 + .3 * i for i in range(31)]
MS = [.15 * i for i in range(1, 45)]


def over_y(m, var):
    y = max(YS, key=lambda y: J(m, var, y))
    y = golden(lambda y: J(m, var, y), y - .3, y + .3)
    return J(m, var, y)


def F(v, K):
    """sup of I over laws with V + m^2/K = v"""
    var = lambda m: v - m * m / K if K else v
    best = max((J(m, var(m), y), m) for m in MS if var(m) > 1e-3 * v for y in YS)
    m = golden(lambda m: over_y(m, var(m)) if var(m) > 0 else -1, max(best[1] - .15, 1e-3), best[1] + .15, 20)
    return max(over_y(m, var(m)) if var(m) > 0 else 0, G(sqrt(v)))


def kappa(P):
    r = sqrt(P)
    q = .5 * erfc(r / sqrt(2))
    return exp(-P / 2) / sqrt(2 * pi) * (log1p(-q) - log(q)) / (2 * r)


def number(v, goal):
    """least K for which a law with V + m^2/K = v has I >= goal"""
    def K(m):
        w = v
        for _ in range(4):
            i = over_y(m, w)
            w += (goal - i) / ((over_y(m, w * (1 + 1e-4)) - i) / (w * 1e-4))
            if not 0 < w < 3 * v:
                return float("inf")
        return m * m / (v - w) if w < v * (1 - 1e-12) else float("inf")
    m = min(MS, key=K)
    if not isfinite(K(m)):
        return float("inf")
    return K(golden(lambda m: -K(m), max(m - .15, .01), m + .15, 24))


def critical(P):
    f = lambda t: number(P * exp(t), G(sqrt(P)) + kappa(P) * (P * exp(t) - P))
    ts = [t for t in (-1.5 + .25 * i for i in range(60)) if P * exp(t) < .05]
    k, t = min((f(t), t) for t in ts)
    return min(k, f(golden(lambda t: -f(t), t - .25, t + .25, 20))) if isfinite(k) else k


def majorant(points):
    hull = [(0., 0.)]
    for p in points:
        while len(hull) > 1 and (hull[-1][1] - hull[-2][1]) * (p[0] - hull[-2][0]) <= (p[1] - hull[-2][1]) * (hull[-1][0] - hull[-2][0]):
            hull.pop()
        hull.append(p)
    return hull


def rate(K):
    vs = [10 ** (-5 + i / 16) for i in range(100)]
    hull = majorant([(v, F(v, K)) for v in vs])
    out = []
    for v in vs:
        i = next(i for i in range(1, len(hull)) if hull[i][0] >= v)
        (a, fa), (b, fb) = hull[i - 1], hull[i]
        out.append([float(f"{v:.5g}"), float(f"{(fa + (fb - fa) * (v - a) / (b - a)) / v / LN2:.5g}")])
    return out


if __name__ == "__main__":
    data = {"rate": {str(K): rate(K) for K in (10**6, 10**12, 0)}, "critical": []}
    for i in range(-40, 41):
        v = 0.0107766 * 10 ** (i / 20 if i < 0 else i / 100)
        k = critical(v)
        if isfinite(k):
            data["critical"].append([float(f"{v:.5g}"), float(f"{k:.6g}")])
    json.dump(data, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data.json"), "w"))
    c = min(data["critical"], key=lambda t: t[1])
    print("least critical number", c, "last power", data["critical"][-1])

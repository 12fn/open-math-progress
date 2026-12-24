"""Tests with ordinary floating point numbers and with formulas that are written again here. Tests, not proofs.
  python3 check.py                 the transform, the tangency, random laws, the case lam >= 400, the bound for the quadrature error
  python3 check.py small FILE      enclosures of "small values" against an own quadrature
  python3 check.py large FILE      enclosures of "large values" against an own quadrature
  python3 check.py testfn FILE     enclosures of "testfn values" against the formula for h
Only the standard library is used."""
import os
import random
import re
import sys
from math import ceil, comb, cos, cosh, exp, log, pi, sin, sqrt

here = os.path.dirname(os.path.abspath(__file__))
CELLS = [[float(v) for v in m.split(",")] for m in re.findall(r"^\{(.*)\}", open(os.path.join(here, "cells.h")).read(), re.M)]


def need(ok, what):
    if not ok:
        print("WRONG:", what)
        sys.exit(1)


def legendre(n):
    out = []
    for i in range(n):
        x = cos(pi * (i + .75) / (n + .5))
        for _ in range(50):
            p, q = 1., 0.
            for j in range(n):
                p, q = ((2 * j + 1) * x * p - j * q) / (j + 1), p
            d = n * (x * p - q) / (x * x - 1)
            x -= p / d
        out.append((x, 2 / ((1 - x * x) * d * d)))
    return out


G = legendre(16)


def bessel(lam):
    """e^(-lam) I_0(lam) and e^(-lam) I_1(lam) from the integral over the circle (exponentially accurate)."""
    n = 64 + 8 * int(sqrt(lam) + 1) * 4
    v = [2 * pi * (k + .5) / n for k in range(n)]
    return sum(exp(-lam * (1 - cos(u))) for u in v) / n, sum(cos(u) * exp(-lam * (1 - cos(u))) for u in v) / n


class Law:
    """f and h for one lam. gauss_b: the kernel exp(-b u^2) with K = 1/lam; otherwise the two terms of the table."""
    def __init__(self, lam, gauss_b=None):
        self.lam, self.b = lam, gauss_b
        self.p0, p1 = bessel(lam)
        self.A = 2 * lam * (self.p0 / p1 - 1)
        if gauss_b is None:
            c = next(c for c in CELLS if c[0] < lam <= c[1])
            self.x0, self.K = c[2], ((c[3] + c[4] * lam, 1), (c[5] + c[6] * lam, 4))
            self.top = 2
        else:
            self.x0, self.top = 0, 3
        n = max(64, int(8 * sqrt(lam)))
        grid = [i / n for i in range(self.top * n + 1)]
        cuts = [0.]
        for a, b in zip(grid, grid[1:]):
            fa, fb = self.f(a + 1e-13), self.f(b - 1e-13)
            if fa * fb < 0:
                lo, hi = a, b
                for _ in range(60):
                    m = (lo + hi) / 2
                    lo, hi = (m, hi) if self.f(m) * fa > 0 else (lo, m)
                cuts.append(lo)
            cuts.append(b)
        self.nodes = []
        for a, b in zip(cuts, cuts[1:]):
            for x, w in G:
                s = (a + b) / 2 + (b - a) / 2 * x
                self.nodes.append((s, 2 * w * (b - a) / 2, self.f(s)))      # the factor 2 of the formula for h is included

    def f(self, s):
        v = 1 - s + self.A * sin(2 * pi * s) / (2 * pi) if s <= 1 else 0.
        if self.b is None:
            for K, m in self.K:
                v += K * ((cos(pi * s / 2) ** (2 * m) / 2 if s <= 1 else 0) - sin(pi * s / 2) ** (2 * m) / 4)
            return v
        g = lambda u: exp(-self.b * u * u)
        return v + (g(s) / 2 - (g(s - 1) + g(s + 1)) / 4) / self.lam

    def h(self, x):
        if self.b is None:
            sinc = lambda u: 1 if u == 0 else sin(pi * u) / (pi * u)
            S = sum(K * 2 * 4. ** -m * sum(comb(2 * m, m + j) * sinc(2 * x + j) for j in range(-m, m + 1)) for K, m in self.K)
        else:
            S = sqrt(pi / self.b) * exp(-pi ** 2 * x * x / self.b) / self.lam
        return sin(pi * x) ** 2 * (1 / (pi * x) ** 2 + self.A / (pi ** 2 * (1 - x * x)) + S)

    def D(self, alpha, y):
        """C(alpha,y) - p0"""
        lam, beta, x0, r = self.lam, self.lam - alpha, self.x0, 0.
        for s, w, f in self.nodes:
            t = 2 * pi * s
            p1, py = 2 * sin(t / 2) ** 2, 2 * (sin(t * y / 2) / y) ** 2 if y else t * t / 2
            if f > 0:
                g = exp(-beta * p1 - alpha * t * t / 2) * (1 + beta * (p1 - py))
            else:
                g = exp(-beta * py - (alpha * 2 * (sin(t * x0 / 2) / x0) ** 2 if alpha else 0))
            r += w * f * (g - exp(-lam * p1))
        return r


def inside(v, lo, hi, tol):
    return lo - tol <= v <= hi + tol


def small(path):
    count = 0
    for row in (list(map(float, l.split())) for l in open(path) if l[0].isdigit()):
        lam, th, y, e = row[1], row[2], row[3], 1e-5
        c = CELLS[int(row[0])]
        H = lambda l, q, v: Law(l).D(q * l, v) / l
        L = Law(lam)
        F = lambda q, v: L.D(q * lam, v) / lam
        need(inside(F(th, y), row[4], row[5], 1e-10), f"H at {row[:4]}: {F(th, y)} not in [{row[4]}, {row[5]}]")
        got = [(H(lam + e, th, y) - H(lam - e, th, y)) / (2 * e), (F(th + e, y) - F(th - e, y)) / (2 * e), (F(th, y + e) - F(th, y - e)) / (2 * e)]
        if y - e < c[2]:
            got[2] = None
        for k, v in enumerate(got):
            need(v is None or inside(v, row[6 + 2 * k], row[7 + 2 * k], 3e-6), f"derivative {k} at {row[:4]}: {v} not in {row[6 + 2 * k:8 + 2 * k]}")
        v = (F(0, y + 1e-3) + F(0, y - 1e-3) - 2 * F(0, y)) / 1e-6
        need(inside(v, row[12], row[13], 1e-3), f"H_yy at {row[:4]}: {v} not in {row[12:14]}")
        count += 5
    need(count > 300, "no values")
    print(f"{count} enclosures of small.cpp agree with an own quadrature")


def large(path):
    count = 0
    for row in (list(map(float, l.split())) for l in open(path) if l[0].isdigit()):
        b, lam, y, e = row[0], row[1], row[2], 1e-3 * row[1]
        L = Law(lam, b)
        need(inside(L.D(0, y), row[3], row[4], 1e-10), f"D at {row[:3]}: {L.D(0, y)} not in {row[3:5]}")
        v = (Law(lam + e, b).D(0, y) - Law(lam - e, b).D(0, y)) / (2 * e)
        need(inside(v, row[5], row[6], 3e-6 * max(abs(v), 1e-3)), f"D_lam at {row[:3]}: {v} not in {row[5:7]}")
        v = (L.D(0, y + 1e-5) - L.D(0, abs(y - 1e-5))) / 2e-5
        need(inside(v, row[7], row[8], 1e-6), f"D_y at {row[:3]}: {v} not in {row[7:9]}")
        if row[9] > -1e8:
            u = 2e-3 / sqrt(lam)
            v = y * y * (L.D(0, y + u) + L.D(0, y - u) - 2 * L.D(0, y)) / u ** 2
            need(inside(v, row[9], row[10], 2e-5 * abs(v)), f"y^2 D_yy at {row[:3]}: {v} not in {row[9:11]}")
        count += 4
    need(count > 200, "no values")
    print(f"{count} enclosures of large.cpp agree with an own quadrature")


def testfn(path):
    count = 0
    for lam, x, lo, hi in (map(float, l.split()) for l in open(path) if l[0].isdigit()):
        h = Law(lam).h(x)
        v = (1 - h) / (x * x if x <= .6 else 1) if x < 1 else -h * pi ** 2 * x * x * (x * x - 1) / sin(pi * x) ** 2
        need(inside(v, lo, hi, 1e-11), f"test function at lam = {lam}, x = {x}: {v} not in [{lo}, {hi}]")
        count += 1
    need(count == 90, "no values")
    print(f"{count} enclosures of testfn.cpp agree with the formula for h")


def transform():
    worst = 0
    for L in [Law(l) for l in (.05, .15, .25, .4, .7, .9, 1.1, 1.5, 2.5)] + [Law(3, 11.), Law(40, 38.), Law(400, 120.)]:
        for x in (.123, .77, 1.31, 2.6, 5.45):
            worst = max(worst, abs(L.h(x) - sum(w * f * cos(2 * pi * s * x) for s, w, f in L.nodes)))
        phi = [w * f * exp(-L.lam * 2 * sin(pi * s) ** 2) for s, w, f in L.nodes]
        worst = max(worst, abs(sum(phi) - L.p0))
        worst = max(worst, abs(sum(p * (2 * pi * s * sin(2 * pi * s) - 4 * sin(pi * s) ** 2) for p, (s, w, f) in zip(phi, L.nodes))))
    need(worst < 1e-12, f"transform or tangency, error {worst}")
    print(f"transform of h, value and slope at the extremal law: largest error {worst:.1e}")


def random_laws(count=150):
    """Jumps on the lattice 1/12. P(|L| < 1) from the Fourier series, E h(L) from the transform."""
    rng, least = random.Random(7), [9., 9.]
    for i in range(count):
        lam = exp(rng.uniform(log(.03), log(40)))
        L = Law(lam) if lam <= 3 else Law(lam, 6.3 * sqrt(lam))
        w = [exp(rng.choice((1, 4)) * rng.gauss(0, 1)) * (rng.random() < .2) for _ in range(48)]
        w[11] += [0, .1, 10][i % 3] * (sum(w) + 1e-9)
        w[rng.randrange(48)] += 1e-3
        tot = sum(w)
        jumps = [((k + 1) / 12, lam * v / tot) for k, v in enumerate(w) if v]
        psi = lambda t: sum(m * 2 * (sin(t * x / 2) / x) ** 2 for x, m in jumps)
        n, P = 4096, 0.
        for j in range(n):
            th = 2 * pi * (j + .5) / n
            P += exp(-psi(12 * th)) * (sin(23 * th / 2) / sin(th / 2)) / n
        E = sum(w * f * exp(-psi(2 * pi * s)) for s, w, f in L.nodes)
        least = [min(least[0], P - E), min(least[1], (E - L.p0) / L.p0)]
        need(P - E > -1e-9 and E - L.p0 > -1e-12, f"law {i}: P = {P}, E h = {E}, p0 = {L.p0}")
    print(f"{count} random laws: P(|L|<1) - E h(L) >= {least[0]:.1e} and (E h(L) - p0)/p0 >= {least[1]:.1e}")


def big_lam():
    """lam >= 400: lam D/P against the claims of Appendix A.3."""
    least = window = 99
    for lam in (400, 900, 2500):
        e = lam ** -.5
        L, P = Law(lam, 6 / e), e / sqrt(2 * pi)
        for y in [1 - q * e for q in (.3, .5, 1, 2, 5)] + [1 + q * e for q in (.3, .5, 1, 2, 5)] + [0, .4, 1.2, 1.5, 2, 2.5, 3, 5, 8, 2.05 / e, 5 / e]:
            v = lam * L.D(0, y) / P / e
            least = min(least, v)
            need(v > .04, f"lam = {lam}, y = {y}")
        for k in range(-6, 7):
            y, u = 1 + k * e / 20, e / 50
            v = e * lam / P * y * y * (L.D(0, y + u) + L.D(0, y - u) - 2 * L.D(0, y)) / u ** 2
            window = min(window, v)
            need(v > 1.29, f"second derivative, lam = {lam}, y = {y}")
    print(f"lam = 400, 900, 2500: outside the window lam D/(P eps) >= {least:.3f}, in the window eps lam y^2 D''/P >= {window:.2f}")


def pads():
    """Crude bounds for the error of the Gauss rule with 20 points: on the ellipse with rho = 4 the integrand is at most M, and the sum
    over all pieces is at most 2*(64/15)*M*4^(-38)/(1-1/16) times the sum of the half lengths."""
    err = lambda M, half: 2 * 64 / 15 * M * 4. ** -38 / (1 - 1 / 16) * half
    # small.cpp: pieces of length <= .1251, lam <= 3, .35 <= y <= 6 (y <= 1.18 for H_yy), x0 <= .5
    sg = 1.875 * .0626
    tau, T = 2 * pi * sg, 2 * pi * (2 + 2.125 * .0626)
    F = 1 + .2 + 4 * cosh(tau) / (2 * pi) + 1.4 * cosh(tau / 2) ** 2 + 2 * cosh(tau / 2) ** 8
    M = 0
    for j in range(566):
        y = .35 + j / 100
        c = cosh((y + .01) * tau)
        py, pd = min((c + 1) / y ** 2, T * T * c / 2), T * c / y ** 2 + 2 * (c + 1) / y ** 3
        up = exp(3 * max((c - 1) / y ** 2, (cosh(tau) - 1), tau * tau / 2))
        r = T * T / 2 + cosh(tau) + 1 + py                             # bounds psi_1, t^2/2, psi_y, kappa and their sums
        M = max(M, F * up * max(r + r, 4 * (r * r + r + r * r), (2 * r) * (1 + 3 * r), pd))
    c = cosh(1.18 * tau)
    p1, p2 = T * c / .87 ** 2 + 2 * (c + 1) / .87 ** 3, T * T * c / .87 ** 2 + 4 * T * c / .87 ** 3 + 6 * (c + 1) / .87 ** 4
    M = max(M, F * exp(3 * (c - 1) / .87 ** 2) * (p2 + 3 * p1 * p1))
    a = err(M, 1)
    need(a < 1e-10, f"pad of small.cpp: {a}")
    # large.cpp
    b_ = 0
    for i in range(2000):
        l0, l1 = 3 * (400 / 3) ** (i / 2000), 3 * (400 / 3) ** ((i + 1) / 2000)
        half = min(.125, .3 / sqrt(l0)) / 2
        sg, b = 1.875 * half, 6.72 * sqrt(l1)
        tau, S, K = 2 * pi * sg, 3 + 2.125 * half, 1 / l0
        T, k0 = 2 * pi * S, exp(b * sg * sg)
        k1, k2 = 2 * b * (sqrt(1 / (2 * b)) * exp(-.5) + sg) * k0, (4 * b * b * (sqrt(1 / b) * exp(-.5) + sg) ** 2 + 2 * b) * k0
        F0, F1, F2 = 1.2 + sg + 1.41 * cosh(tau) / (2 * pi) + K * k0, 1 + 1.41 * cosh(tau) + K * k1, 2 * pi * 1.41 * cosh(tau) + K * k2
        dF, E1, p1, Y = 3 * cosh(tau) / (2 * pi) + K * K * k0, exp(l1 * (cosh(tau) - 1)), cosh(tau) + 1, max(8, 2.6 * sqrt(l1))
        for j in range(201):
            y = Y * j / 200
            c = cosh(y * tau)
            py, pd = T * T * c / 2, T ** 3 * c / 12
            if y:
                py, pd = min(py, (c + 1) / y ** 2), min(pd, T * c / y ** 2 + 2 * (c + 1) / y ** 3)
            Ey = exp(l1 * ((c - 1) / y ** 2 if y else tau ** 2 / 2))
            D = max(l1 * E1 * (p1 + py), Ey + E1)
            b_ = max(b_, err(max(F0 * D, dF * D + F0 * max(E1 * (p1 + py) * (1 + l1 * p1), p1 * E1 + py * Ey), F0 * l1 * pd * max(E1, Ey)), 1.5))
        c = cosh(1.11 * tau)
        q, Ey = l1 * (c + 1) / .81, exp(l1 * (c - 1) / .81)
        b_ = max(b_, err(max((S * S * F2 + 4 * S * F1 * (1 + q) + F0 * (2 + 10 * q + 4 * q * q)) * Ey, 1.3 * F0 * l1 * E1 * T ** 4 * c / 2), 1.5))
    need(b_ < 1e-11, f"pad of large.cpp: {b_}")
    print(f"error of the Gauss rule: below {a:.0e} (allowed 1e-9) for small.cpp and below {b_:.0e} (allowed 1e-10) for large.cpp")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        {"small": small, "large": large, "testfn": testfn}[sys.argv[1]](sys.argv[2])
    else:
        transform()
        random_laws()
        big_lam()
        pads()
        print("the bound 1 - exp(-1/c^2) I_0(1/c^2):", ", ".join(f"c = {c:g}: {1 - bessel(1 / c ** 2)[0]:.6f}" for c in (1, 1.5, 2, 3)))

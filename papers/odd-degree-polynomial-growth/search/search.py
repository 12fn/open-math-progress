"""A search for numbers zeta_v that beat the formulas. Floating point, many random starts, needs numpy and scipy.
Usage: python3 search/search.py [number of random pairs, default 2000]. One to two minutes on one core. This is evidence, not proof."""
import sys
import warnings
import numpy as np
from scipy.optimize import minimize

warnings.filterwarnings("ignore")


def best(n, r1, r2, tries, rng):
    """largest ln|f(r2)/f(r1)| found over |zeta_v| <= 1, sum zeta_v = 0"""
    top = -1e9
    J = np.vstack([np.r_[np.ones(n), np.zeros(n)], np.r_[np.zeros(n), np.ones(n)]])

    def minus(v):
        z = v[:n] + 1j * v[n:]
        A, B = 1 + r2 * z, 1 + r1 * z
        g = r2 / A - r1 / B
        return -np.sum(np.log(abs(A) + 1e-300) - np.log(abs(B) + 1e-300)), -np.r_[g.real, -g.imag]

    cons = [{"type": "eq", "fun": lambda v: J @ v, "jac": lambda v: J},
            {"type": "ineq", "fun": lambda v: 1 - v[:n] ** 2 - v[n:] ** 2,
             "jac": lambda v: np.hstack([-2 * np.diag(v[:n]), -2 * np.diag(v[n:])])}]
    for t in range(tries):
        a = rng.uniform(0, 2 * np.pi, n)
        if t % 3 == 1:
            a = np.where(rng.random(n) < .5, 1, -1) * rng.uniform(1.2, 2.0) + .3 * rng.normal(size=n)
        start = np.r_[np.cos(a), np.sin(a)] * (rng.uniform(.3, 1) if t % 2 else 1)
        v = minimize(minus, start, jac=True, constraints=cons, method="SLSQP", options={"maxiter": 300, "ftol": 1e-14}).x
        z = v[:n] + 1j * v[n:]
        z = z - z.mean()
        z = z / max(1, abs(z).max())        # now the conditions hold up to rounding
        value = np.sum(np.log(abs(1 + r2 * z) / abs(1 + r1 * z)))
        if value > top:
            top = value
    return top


def formula(n, r1, r2):
    """the same for u and -u/(2m) +- i sqrt(1-u^2/(4m^2)), m times each, with the best u in [0,1]"""
    m = (n - 1) // 2
    h = lambda u: np.log((1 + r2 * u) / (1 + r1 * u)) + m * np.log((1 + r2 * r2 - r2 * u / m) / (1 + r1 * r1 - r1 * u / m))
    u = np.linspace(0, 1, 200001)
    k = h(u).argmax()
    return h(u)[k], u[k]


rng = np.random.default_rng(20261223)
excess, short, k = -1, -1, 0
for n in range(3, 16, 2):
    for rho in (.01, .1, .4, .8, 1, 1.2, 1.5, 2.5, 10, 100):
        m = (n - 1) // 2
        u = min(1, m * rho / (m + 1))
        F = np.log1p(rho * u) + m * np.log(1 + rho * rho - rho * u / m)
        f = best(n, 0, rho, 15, rng)
        excess, short, k = max(excess, f / F - 1), max(short, 1 - f / F), k + 1
print(f"r1=0, n=3..15, rho from 0.01 to 100: {k} cases; relative excess below 1e-10: {excess < 1e-10}; formula reached up to 1e-8: {short < 1e-8}", flush=True)
excess, short, ones, count = -1, -1, 0, int(sys.argv[1]) if len(sys.argv) > 1 else 2000
for _ in range(count):
    n = int(rng.choice([3, 5, 7, 9, 11]))
    r2 = 1 if rng.random() < .4 else rng.uniform(.05, 1)
    r1 = r2 * rng.uniform(.02, .995)
    f = best(n, r1, r2, 12, rng)
    F, u = formula(n, r1, r2)
    excess, short, ones = max(excess, f / F - 1), max(short, 1 - f / F), ones + (u == 1)
print(f"0<r1<r2<=1, n=3..11: {count} random pairs; relative excess below 1e-10: {excess < 1e-10}; formula reached up to 1e-8: {short < 1e-8}; best u is 1 in {ones}", flush=True)
excess = -1
for r in np.linspace((1 + 13 ** .5) / 6, .999, 40):       # degree 3, Clunie's value
    excess = max(excess, best(3, r, 1, 30, rng) / np.log(2 / (1 + r ** 3)) - 1)
print(f"n=3, r2=1, 40 values of r1 from (1+sqrt 13)/6 to 0.999: Clunie's value (1+r^3)/2 is not beaten by more than 1e-10: {excess < 1e-10}")
f, F = best(3, .9, 5, 30, rng), formula(3, .9, 5)[0]
print(f"outside the range, n=3, r1=0.9, r2=5: found {np.exp(f):.1f}, formula {np.exp(F):.1f}; f=1-z^3 gives {abs(1 - 5 ** 3) / abs(1 - .9 ** 3):.1f}")

"""Untrusted polynomial predictors by complex sampling of the raw point forces."""

from explore import *
import json
from scipy.optimize._numdiff import approx_derivative


def F(x, t, sym):
    u = x[:8]
    d = np.sqrt(t / 100) if not sym else np.clongdouble("0.0001")
    z = solve(u, d)
    mu = solve(u, d, True)[0]
    if sym:
        # extrapolate forces to zero, avoiding division by zero
        z = (4 * solve(u, d / 2) - z) / 3
        mu = solve(u, 0, True)[0]
        z[-1] = x[8] - 3.04 - t / 10
    return np.r_[z, mu - x[8]]


def make(sym, n):
    x = np.array([0.444, 0.624, 0.757, 0.28, 0.72, -1.155, -0.483, 1.94, 3.125])
    data = []
    for i in range(n):
        t = (2 * i + 1) / 100
        # improve conditioning of symmetric extrapolation
        x = root(lambda v: np.asarray(F(v, t, sym).real, float), x, tol=1e-10).x
        inv = np.linalg.inv(
            approx_derivative(lambda v: np.asarray(F(v, t, sym).real, float), x)
        )
        values = []
        for k in range(24):
            v = x.astype(np.clongdouble)
            a = t + 0.024 * np.exp(2j * np.pi * k / 24)
            for _ in range(10):
                v -= inv @ F(v, a, sym)
            values.append(v)
        co = (np.fft.fft(np.array(values), axis=0).real / 24)[:9].T * (
            0.02 / 0.024
        ) ** np.arange(9)
        data.append([[round(y * 10**22) for y in row] for row in co])
    return data


if __name__ == "__main__":
    with open("cert.json", "w") as f:
        json.dump([make(False, 145), make(True, 55)], f)

"""Audit: numerically maximize |<phi_1...phi_N|H>| over GENERAL (non-symmetric) complex
product states, plus symmetric ones, using exact X-basis coefficients from exact.py.
overlap = sum_m C_m e_m, e_m = [s^m] prod_i (z_i + t_i s)  (X-basis bra coordinates)."""
import sys
import numpy as np
from scipy.optimize import minimize
from exact import coeffs, delta_lam
from math import comb
import mpmath as mp

def run(N, k=9, restarts=60, seed=0):
    A = coeffs(N, k)
    C = np.array([float(mp.mpf(a)/mp.mpf(2)**N) for a in A])
    rng = np.random.default_rng(seed)

    def overlap(x):
        th, al, be = x[:N], x[N:2*N], x[2*N:]
        z = np.cos(th)*np.exp(1j*al); t = np.sin(th)*np.exp(1j*be)
        poly = np.array([1.0+0j])
        for i in range(N):
            poly = np.convolve(poly, np.array([z[i], t[i]]))
        return poly @ C

    f = lambda x: -abs(overlap(x))**2
    best = 0; bestx = None
    for r in range(restarts):
        x0 = rng.uniform(0, 2*np.pi, 3*N)
        res = minimize(f, x0, method="L-BFGS-B", options={"maxiter": 3000})
        v = np.sqrt(-res.fun)
        if v > best:
            best, bestx = v, res.x
    # symmetric product states, dense scan over the Bloch sphere (theta, phase)
    sym = 0
    for th in np.linspace(0, np.pi/2, 721):
        for ph in np.linspace(0, 2*np.pi, 721):
            z, t = np.cos(th), np.sin(th)*np.exp(1j*ph)
            e = np.array([comb(N, m)*z**(N-m)*t**m for m in range(N+1)])
            sym = max(sym, abs(e @ C))
    D, lam = delta_lam(N, 4)
    print(f"N={N}: general-product best={best:.12f} symmetric-scan best={sym:.12f} "
          f"closed form 1/2+Delta={float(0.5+D):.12f} source cap 1/2+lam={float(0.5+lam):.12f}",
          flush=True)
    th = bestx[:N] % np.pi
    print("   best theta spread (mod pi):", np.round(np.sort(np.minimum(th, np.pi-th)), 3)[[0, -1]])

if __name__ == "__main__":
    for N in map(int, sys.argv[1:]):
        run(N)

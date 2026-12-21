"""Audit: alternating (site-by-site exact) maximization over general complex product
states; each update is optimal for that site, so the overlap is monotone."""
import sys, numpy as np, mpmath as mp
from exact import coeffs, delta_lam
def run(N, restarts=200, seed=1):
    A = coeffs(N, 9); C = np.array([float(mp.mpf(a)/mp.mpf(2)**N) for a in A])
    rng = np.random.default_rng(seed); best = 0; tops = []
    for r in range(restarts):
        v = rng.normal(size=(N, 2)) + 1j*rng.normal(size=(N, 2))
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        prev = -1
        for sweep in range(400):
            for i in range(N):
                poly = np.array([1.0+0j])
                for k in range(N):
                    if k != i: poly = np.convolve(poly, v[k])
                a = poly @ C[:N]; b = poly @ C[1:]
                g = np.array([a, b]).conj(); v[i] = g/np.linalg.norm(g)
            val = np.sqrt(abs(a)**2+abs(b)**2)
            if abs(val-prev) < 1e-15: break
            prev = val
        tops.append(val); best = max(best, val)
    D, lam = delta_lam(N, 4)
    tops = np.array(tops)
    print(f"N={N}: alt-max best={best:.13f} closed={float(0.5+D):.13f} cap={float(0.5+lam):.13f} "
          f"exceed_closed_by>1e-12: {(tops > float(0.5+D)+1e-12).sum()} "
          f"distinct local maxima: {np.unique(np.round(tops, 8))[-5:]}", flush=True)
for N in map(int, sys.argv[1:]): run(N)

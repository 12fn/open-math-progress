"""Own numerics: sigma, tau on L; Y', Y''; spot checks at q = 400 and q = 1000."""
from math import gcd
import numpy as np
from scipy.optimize import brentq
from ks import indices

def st(h):
    s, t, _ = indices(h)
    return s, t

xi = lambda s: np.arccos(s) / (2 * np.pi)

# 1. grid over L
hs = np.linspace(0.4145, 0.4355, 43)
S = np.array([st(h) for h in hs])
x, y = xi(S[:, 0]), xi(S[:, 1])
dx, dy = np.gradient(x, hs), np.gradient(y, hs)
Yp = dy / dx
Ypp = np.gradient(Yp, hs) / dx
print("sigma range", S[:, 0].min(), S[:, 0].max(), " tau range", S[:, 1].min(), S[:, 1].max())
print("sigma_h range", np.gradient(S[:, 0], hs).min(), np.gradient(S[:, 0], hs).max())
print("tau_h range", np.gradient(S[:, 1], hs).min(), np.gradient(S[:, 1], hs).max())
print("Y' range", Yp.min(), Yp.max(), "  Y'' range (interior)", Ypp[2:-2].min(), Ypp[2:-2].max())
print("xi(L) =", x[0], x[-1])

def hstar(p, q):
    return brentq(lambda h: xi(st(h)[0]) - p / q, 0.4145, 0.4355, xtol=1e-15)

for q in (400, 1000):
    n = q // 4
    lo, hi = 12 * q // 100 + 1, (13 * q - 1) // 100
    cands = [p for p in range(lo, hi + 1) if gcd(p, q) == 1]
    print(f"\nq={q} n={n} coprime numerators in qI: {cands}")
    for p in cands:
        h = hstar(p, q)
        s, t = st(h)
        e = 1e-6
        sh = (st(h + e)[0] - st(h - e)[0]) / (2 * e)
        th = (st(h + e)[1] - st(h - e)[1]) / (2 * e)
        qY = q * xi(t)
        Tn_s = np.cos(n * np.arccos(s)); Tn_t = np.cos(n * np.arccos(t))
        theta = np.arccos(s)
        dTn = n * np.sin(n * theta) / np.sin(theta) * sh      # d/dh T_n(sigma)
        detp = dTn * Tn_t                                     # (det H)' at h*
        print(f" p={p}: h*={h:.12f} sigma={s:.10f} tau={t:.10f} q*Y={qY:.6f} "
              f"dist_to_Z={abs(qY-round(qY)):.4f} T_n(sig)={Tn_s:.1e} T_n(tau)={Tn_t:.4f} "
              f"sigma_h={sh:.5f} (detH)'={detp:.3f} c=T_n(tau)/(tau-sig)={Tn_t/(t-s):.3f}")

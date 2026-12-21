# Independent high-precision symmetric optimum and asymptotic ratio check.
# Symmetric reduction (Hubener et al. 0905.4822) is used here; general products were checked in indep.py.
import sys, math
from math import comb
import mpmath as mp
import numpy as np

mp.mp.dps = 60

def s_of(N, k):
    return [(-1) ** (comb(t, k) % 2) for t in range(N + 1)]

def sym_val_mp(N, s, th, ph):
    c, sn = mp.cos(th / 2), mp.sin(th / 2)
    tot = mp.mpc(0)
    for t in range(N + 1):
        tot += comb(N, t) * s[t] * c ** (N - t) * sn ** t * mp.expj(-ph * t)
    return abs(tot) / mp.mpf(2) ** (mp.mpf(N) / 2)

def coarse_complex(N, s, n=721):
    t = np.arange(N + 1)
    # log-binomials to avoid overflow
    lb = np.array([math.lgamma(N + 1) - math.lgamma(j + 1) - math.lgamma(N - j + 1) for j in range(N + 1)])
    phis = np.linspace(0, 2 * math.pi, n, endpoint=False)
    E = np.exp(-1j * np.outer(phis, t))
    best = (0, None)
    for th in np.linspace(1e-9, math.pi - 1e-9, n):
        lw = lb + (N - t) * math.log(math.cos(th / 2)) + t * math.log(math.sin(th / 2)) - N / 2 * math.log(2)
        w = np.array(s) * np.exp(lw)
        v = np.abs(E @ w)
        i = int(np.argmax(v))
        if v[i] > best[0]:
            best = (v[i], (th, phis[i]))
    return best

def main():
    for D, N in [(16, 64), (16, 128), (16, 256), (16, 512), (16, 1024), (32, 64), (32, 256), (64, 64)]:
        k = D // 2 + 1; s = s_of(N, k)
        cb = coarse_complex(N, s, n=721 if N <= 256 else 361)
        th0, ph0 = cb[1]
        # refine in theta at the coarse phi, and in both via mp.findroot on gradient is fiddly; use 2D local maximize
        f = lambda th, ph: -sym_val_mp(N, s, th, ph)
        # golden-section in theta at phi=ph0 then check phi perturbation
        lo, hi = th0 - 2 * math.pi / 720, th0 + 2 * math.pi / 720
        g = (mp.sqrt(5) - 1) / 2
        a, b = mp.mpf(lo), mp.mpf(hi)
        for _ in range(140):
            c1 = b - g * (b - a); c2 = a + g * (b - a)
            if f(c1, ph0) < f(c2, ph0): b = c2
            else: a = c1
        th = (a + b) / 2
        M = sym_val_mp(N, s, th, ph0)
        dphi = max(sym_val_mp(N, s, th, ph0 + e) for e in (1e-4, -1e-4)) - M
        a_ = mp.pi / D; c = mp.cos(a_)
        A = 4 * mp.tan(a_) / (D * mp.sin(2 * a_))
        lead = N * A ** 2 * c ** (2 * N)
        B = mp.mpf(2) / D * sum(mp.cos(j * a_) ** (N - 2) for j in range(1, D // 2, 2))
        # source lambda_N (Eq. 29 as quoted)
        lam = mp.mpf(2) / D * sum(mp.sign(mp.cos(j * a_)) * mp.cos(mp.pi / 4 - j * a_) ** N / abs(mp.cos(2 * j * a_))
                                  for j in range(1, D, 2))
        print(f"D={D} N={N} coarse={cb[0]:.12f} phi0={ph0:.6f} M={mp.nstr(M, 20)} dphi(1e-4)={mp.nstr(dphi, 3)}  "
              f"M-1/2={mp.nstr(M - 0.5, 12)} ratio_lead={mp.nstr((M - 0.5) / lead, 12)} ratio_NB2={mp.nstr((M - 0.5) / (N * B * B), 12)} "
              f"(3/4-E_G)/lead={mp.nstr((M * M - 0.25) / lead, 12)} lam29={mp.nstr(lam, 8)} M-1/2<lam:{M - 0.5 < lam}", flush=True)

main()

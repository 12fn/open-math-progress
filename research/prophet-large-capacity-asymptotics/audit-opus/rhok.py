"""Independent float evaluation of rho_k from the refereed one-Poisson recursion.
v_0=d, v_j(s)=int_0^inf e^{-u}[v_{j-1}(s+u)-g(s+u)-lam]^+ du, root v_{k-1}(0)=lam, rho=1/(1+lam).
Exact exponential integration of the piecewise-linear interpolant of the integrand on a uniform grid."""
import sys
import numpy as np
from scipy.signal import lfilter
from scipy.stats import poisson
from scipy.optimize import brentq


def setup(k, h):
    S = k + 16*np.sqrt(k) + 40
    s = np.arange(0, S+h/2, h)
    g = poisson.sf(k-1, s)                    # P(N>=k)
    j = np.arange(k)
    # d(s)=E(k-N)^+ = sum_{j<k} (k-j) P(N=j)
    d = np.zeros_like(s)
    for jj in range(k):
        d += (k-jj)*poisson.pmf(jj, s)
    return s, g, d


def F(lam, k, h, g, d):
    a = np.exp(-h)
    w0 = 1 - (1-a)/h
    w1 = (1-a)/h - a
    v = d
    for _ in range(k-1):
        f = np.maximum(v - g - lam, 0.0)
        x = np.empty_like(f)
        x[:-1] = w0*f[:-1] + w1*f[1:]
        x[-1] = 0.0
        v = lfilter([1.0], [1.0, -a], x[::-1])[::-1]
    return v[0] - lam


def rho(k, h):
    s, g, d = setup(k, h)
    lam = brentq(F, 1e-6, 2.0, args=(k, h, g, d), xtol=1e-15, rtol=1e-15)
    return 1/(1+lam), lam


if __name__ == '__main__':
    ks = [int(x) for x in sys.argv[2:]]
    fac = float(sys.argv[1])
    for k in ks:
        h = fac*np.sqrt(k)
        r1, l1 = rho(k, h)
        r2, l2 = rho(k, h/2)
        lr = l2 + (l2-l1)/3        # Richardson, O(h^2)
        print(k, f"h={h:.4g}", f"rho(h)={r1:.12f}", f"rho(h/2)={r2:.12f}",
              f"rho_rich={1/(1+lr):.12f}",
              f"sqrtk*lam={np.sqrt(k)*lr:.8f}", f"sqrtk*(1-rho)={np.sqrt(k)*(1-1/(1+lr)):.8f}",
              flush=True)

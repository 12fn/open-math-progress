"""Auditor analysis: distances from residue counts, normalized statistics vs claimed limits,
plus an independent-Poisson proxy at the same n and at astronomically large n."""
import sys, glob, math
import numpy as np
from scipy.special import digamma
from scipy import stats

rng = np.random.default_rng(7)


def f4(b2, b3):
    # max x + floor((b3-x)/3), 0<=x<=min(b2,b3): groups (2,3) and (3,3,3)
    best = np.zeros_like(b2)
    top = np.minimum(b2, b3)
    for x in range(int(top.max())+1):
        ok = x <= top
        val = x + (b3-x)//3
        best = np.where(ok & (val > best), val, best)
    return best


def stats_from_counts(c, n):
    """c: (N,12) counts by half-length mod 12. returns dict k-> normalized statistic"""
    L = math.log(n); out = {}
    tot = c.sum(1)
    m = L/2; out[2] = (tot - m)/math.sqrt(m)                    # X2 = number of cycles
    b1 = c[:, 1::2].sum(1); m = L/4
    d3 = -(-(n-b1)//2); out[3] = (n-2*d3 - m)/math.sqrt(m)
    b = [c[:, r::3].sum(1) for r in range(3)]; m = L/6
    s = b[1] + b[2]//2; d4 = -(-(n-s)//3); out[4] = (n-3*d4 - 1.5*m)/math.sqrt(m)
    b = [c[:, r::4].sum(1) for r in range(4)]; m = L/8
    s = b[1] + f4(b[2], b[3]); d5 = -(-(n-s)//4); out[5] = (n-4*d5 - 2*m)/math.sqrt(m)
    return out


def lam(n, q, r):
    """sum_{1<=j<=n, j=r mod q} 1/(2j), via digamma (float)."""
    if r == 0:
        Lr = n//q
        return (digamma(Lr+1) - digamma(1))/(2*q)
    Lr = (n - r)//q
    return (digamma(Lr+1+r/q) - digamma(r/q))/(2*q)


def poisson_proxy(n, N):
    """b_r independent Poisson(lambda_r(n)); build the same statistics (n given exactly as int)."""
    out = {}; L = math.log(n)
    tot = sum(rng.poisson(lam(n, 1, 0), N) for _ in [0])
    m = L/2; out[2] = (tot - m)/math.sqrt(m)
    b1 = rng.poisson(lam(n, 2, 1), N); m = L/4
    out[3] = (n - 2*(-(-(n-b1)//2)) - m)/math.sqrt(m)
    b = [rng.poisson(lam(n, 3, r), N) for r in range(3)]; m = L/6
    s = b[1] + b[2]//2; out[4] = (n-3*(-(-(n-s)//3)) - 1.5*m)/math.sqrt(m)
    b = [rng.poisson(lam(n, 4, r), N) for r in range(4)]; m = L/8
    s = b[1] + f4(b[2], b[3]); out[5] = (n-4*(-(-(n-s)//4)) - 2*m)/math.sqrt(m)
    return out


def limit_samples(N):
    Z = rng.standard_normal((N, 4))
    return {2: Z[:, 0], 3: Z[:, 0], 4: Z[:, 0] + Z[:, 1]/2,
            5: Z[:, 0] + np.minimum(Z[:, 2], (2*Z[:, 1]+Z[:, 2])/3)}


def summ(x):
    return f"mean={x.mean():+.4f} var={x.var():.4f} skew={stats.skew(x):+.4f} exkurt={stats.kurtosis(x):+.4f}"


if __name__ == '__main__':
    lim = limit_samples(2_000_000)
    print('LIMIT  ', {k: summ(v) for k, v in lim.items()})
    for f in sys.argv[1:]:
        n = int(f.split('_')[-1].split('.')[0])
        c = np.loadtxt(f, dtype=np.int64)
        st = stats_from_counts(c, n); px = poisson_proxy(n, len(c))
        print(f'\n== {f}  n={n}  samples={len(c)}  sqrt(m_1)={math.sqrt(math.log(n)/2):.3f}')
        for k in (2, 3, 4, 5):
            ks = stats.ks_2samp(st[k], px[k]).statistic
            print(f' k={k} data : {summ(st[k])}')
            print(f'     proxy: {summ(px[k])}   KS(data,proxy)={ks:.4f}')

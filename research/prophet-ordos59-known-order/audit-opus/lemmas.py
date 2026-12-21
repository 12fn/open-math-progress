"""Independent numerical audit of the analytic lemmas in ../proof.md (written from the text only).
Checks: root C (b=0) vs known rho_k; Stein bound (3) with the stated lambdas; the max-drop claim;
the single-trial inequality (16) on a (t,b,p,m) grid; (15); monotonicity of promotion costs."""
import sys, math
import numpy as np
from scipy.stats import poisson
from scipy.optimize import brentq
from math import comb

def lam(k):
    return {4: 0.217, 5: 0.192}.get(k, 4**(k-1)/(k*comb(2*k, k)))

H = 2e-4
def setup(k):
    tmax = 3*k + 12
    t = np.arange(0, tmax+H/2, H)
    F = poisson.cdf(k-1, t)
    d = sum((k-i)*poisson.pmf(i, t) for i in range(k))
    return t, F, d

def revint(t, y):
    # int_t^inf y ds by reverse cumulative trapezoid
    seg = 0.5*(y[1:]+y[:-1])*H
    out = np.zeros_like(y)
    out[:-1] = np.cumsum(seg[::-1])[::-1]
    return out

def vs(k, C, b, t, F, d):
    a = C - F
    v = [d - b]
    for m in range(1, k):
        g = np.maximum(v[-1] - a, 0.0)
        v.append(np.exp(t) * revint(t, np.exp(-t)*g))
    return v  # v[0..k-1]

def root(k):
    t, F, d = setup(k)
    f = lambda C: 1 - C + vs(k, C, 0.0, t, F, d)[k-1][0]
    return brentq(f, 1.0000001, 3.0, xtol=1e-13)

def stein_sup(k, lamv):
    ts = np.linspace(1e-3, 6*k+10, 200001)
    pi = lambda n: poisson.pmf(n, ts)
    d = sum((k-i)*pi(i) for i in range(k))
    h = d - (k - ts)
    L = d*h/(ts**2*pi(k-1))
    return L.max(), ts[L.argmax()]

def stein_random(k, lamv, trials=20000, rng=np.random.default_rng(1)):
    worst = 1e9
    for _ in range(trials):
        n = rng.integers(1, 25)
        p = rng.random(n) ** rng.choice([0.3, 1, 3])
        if rng.random() < 0.3:
            p[rng.random(n) < 0.3] = 1.0
        dist = np.zeros(n+1); dist[0] = 1
        for q in p:
            dist[1:] = dist[1:]*(1-q) + dist[:-1]*q; dist[0] *= (1-q)
        lhs = sum((k-i)*dist[i] for i in range(min(k, n+1)))
        tt = p.sum()
        dd = sum((k-i)*poisson.pmf(i, tt) for i in range(k))
        worst = min(worst, lhs - dd + lamv*(p**2).sum())
    return worst

def trial_check(k, C, bs, ps):
    t, F, d = setup(k)
    lamv = lam(k)
    nt = int(round((2*k+4)/H))  # t range checked
    worst = {m: (-1e9, None) for m in range(1, k)}
    for b in bs:
        v0 = vs(k, C, b, t, F, d)
        U0 = [C*m - d + b + v0[m] for m in range(k)]
        for p in ps:
            ip = int(round(p/H)); p = ip*H
            v1 = vs(k, C, b + lamv*p*p, t, F, d)
            U1 = [C*m - d + b + lamv*p*p + v1[m] for m in range(k)]
            for m in range(1, k):
                W = (1-p)*U1[m][ip:ip+nt] + p*U1[m-1][ip:ip+nt] - U0[m][:nt]
                j = W.argmax()
                if W[j] > worst[m][0]:
                    worst[m] = (W[j], (b, p, t[j]))
    return worst

def mono_check(k, C):
    # promotion cost U_m-U_{m-1} nondecreasing in t (b fixed) and in b (t fixed); (15) in continuation
    t, F, d = setup(k)
    bs = [0, 0.01, 0.05, 0.2, 0.5, 1, 2]
    res = {}
    costs = []
    for b in bs:
        v = vs(k, C, b, t, F, d)
        U = [C*m - d + b + v[m] for m in range(k)]
        costs.append([U[m]-U[m-1] for m in range(1, k)])
        for m in range(1, k):
            c = U[m]-U[m-1]
            res.setdefault('min dcost/dt', []).append(np.diff(c[: int((2*k+4)/H)]).min())
    for i in range(len(bs)-1):
        for m in range(k-1):
            res.setdefault('min dcost/db', []).append((costs[i+1][m]-costs[i][m])[: int((2*k+4)/H)].min())
    # (15): R_{m-1}-R_m >= 2 lam H_m where v_{m-1} >= a
    lamv = lam(k); worst15 = 1e9
    for b in [0, 0.02, 0.1, 0.4]:
        v = vs(k, C, b, t, F, d); vb = vs(k, C, b+1e-5, t, F, d)
        a = C - F
        R = [-np.gradient(x, H) for x in v]
        for m in range(1, k):
            Hm = 1 + (vb[m]-v[m])/1e-5
            mask = (v[m-1] >= a + 1e-6); mask[: 2] = mask[:2]; mask[-5:] = False
            if mask.any():
                worst15 = min(worst15, ((R[m-1]-R[m]) - 2*lamv*Hm)[mask][5:-5].min() if mask.sum() > 10 else 1e9)
    res['min (15) slack'] = [worst15]
    return {kk: min(vv) for kk, vv in res.items()}

if __name__ == '__main__':
    ks = [int(x) for x in sys.argv[1:]] or [4, 5, 6]
    for k in ks:
        C = root(k)
        print(f'k={k} root C={C:.12f}  1/C={1/C:.12f}', flush=True)
        if True:
            print('  stein sup L =', stein_sup(k, lam(k)), ' lambda used', lam(k), ' lambda_k', 4**(k-1)/(k*comb(2*k, k)), flush=True)
            print('  stein random worst slack', stein_random(k, lam(k), 5000), flush=True)
            print('  mono', mono_check(k, C), flush=True)
            bs = [0, 1e-3, 0.01, 0.03, 0.08, 0.15, 0.3, 0.6, 1.0, 2.0]
            ps = [0.0004, 0.002, 0.01, 0.03, 0.06, 0.1, 0.15, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]
            w = trial_check(k, C, bs, ps)
            for m, (val, arg) in w.items():
                print(f'  (16) m={m}: max W(p)-W(0) = {val:.3e} at (b,p,t)={arg}', flush=True)

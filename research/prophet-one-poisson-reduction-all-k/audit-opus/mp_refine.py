"""High-precision minimization of the one-Poisson count formula (audit code).
Exact rational-free mpmath evaluation of B/D; Newton on the gradient
(numerical mp derivatives) from a float start found by Nelder-Mead."""
import sys
import mpmath as mp
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ratio import ratio, pois_laws

mp.mp.dps = 40

def ratio_mp(mus, k):
    def cp(mu):
        v = [mp.e ** (-mu)]
        for i in range(1, k): v.append(v[-1] * mu / i)
        v.append(1 - mp.fsum(v)); return v
    def conv(a, b):
        c = [mp.mpf(0)] * (k + 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[min(k, i + j)] += x * y
        return c
    live = [mp.mpf(1)] + [mp.mpf(0)] * k
    unc = list(live)
    B = mp.mpf(0); D = mp.mpf(k + 1); st = mp.mpf(0)
    for j in range(1, k):
        X = cp(mus[j - 1])
        live = conv(live, X); unc = conv(unc, X)
        dj = mp.fsum((k - s) * unc[s] for s in range(k + 1))
        fj = mp.fsum(live[:j])
        for s in range(j): live[s] = mp.mpf(0)
        B += j * fj; D -= fj * dj; st += fj
    B += k * (1 - st)
    return B / D

if __name__ == '__main__':
    rng = np.random.default_rng(7)
    for k in [int(a) for a in sys.argv[1:]]:
        bv, bx = np.inf, None
        for s in range(20):
            r = minimize(lambda y: ratio(pois_laws(y, k), k), rng.normal(0, 1, k - 1),
                         method='Nelder-Mead', options={'xatol': 1e-11, 'fatol': 1e-16, 'maxiter': 40000})
            if r.fun < bv: bv, bx = r.fun, r.x
        x = [mp.mpf(float(np.exp(v))) for v in bx]
        n = k - 1
        f = lambda *m: ratio_mp(list(m), k)
        for it in range(12):
            g = [mp.diff(f, x, tuple(1 if i == a else 0 for i in range(n))) for a in range(n)]
            H = mp.matrix(n, n)
            for a in range(n):
                for b in range(n):
                    o = [0] * n; o[a] += 1; o[b] += 1
                    H[a, b] = mp.diff(f, x, tuple(o))
            step = mp.lu_solve(H, mp.matrix(g))
            x = [x[i] - step[i] for i in range(n)]
            if max(abs(s) for s in step) < mp.mpf(10) ** -30: break
        val = f(*x)
        eig = mp.eig(H)[0]
        print(f'k={k} rho_poisson = {mp.nstr(val, 30)}')
        print(f'   mu = {[mp.nstr(v, 20) for v in x]}')
        print(f'   |grad| = {mp.nstr(max(abs(v) for v in g), 3)}  Hessian eigenvalues = {[mp.nstr(mp.re(e), 6) for e in eig]}')
        sys.stdout.flush()

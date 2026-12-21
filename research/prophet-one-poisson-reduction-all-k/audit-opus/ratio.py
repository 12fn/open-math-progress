"""Independent audit code (Opus referee). Evaluates the count formula two ways
and minimizes it over (a) one capped Poisson per block, (b) Poisson + n free
Bernoullis per block (realizable Bernoulli sums), (c) arbitrary capped laws.
Written from the statement only; does not import grind code."""
import sys, math
import numpy as np
from scipy.optimize import minimize
from scipy.stats import poisson

def capped_pois(mu, k):
    if np.isinf(mu):
        v = np.zeros(k + 1); v[k] = 1.0; return v
    v = np.empty(k); v[0] = math.exp(-mu)
    for i in range(1, k): v[i] = v[i - 1] * mu / i
    return np.append(v, max(0.0, 1.0 - v.sum()))

def conv_cap(a, b, k):
    c = np.convolve(a, b)
    out = c[:k + 1].copy(); out[k] += c[k + 1:].sum(); return out

def BD_T(laws, k):
    """B=E T, D=k+1-E d_T via forward live mass (T definition)."""
    live = np.zeros(k + 1); live[0] = 1.0       # live mass by S (capped)
    unc = np.zeros(k + 1); unc[0] = 1.0         # unconditional S_j
    B = 0.0; D = k + 1.0; stopped = 0.0
    for j in range(1, k):
        X = laws[j - 1]
        live = conv_cap(live, X, k); unc = conv_cap(unc, X, k)
        dj = sum((k - s) * unc[s] for s in range(k + 1))
        fj = live[:j].sum()                     # S_j < j
        live[:j] = 0.0
        B += j * fj; D -= fj * dj; stopped += fj
    B += k * (1 - stopped)
    return B, D

def BD_base(laws, k):
    """base/proof.md (1): t-vector shift recursion."""
    a = np.zeros(k + 1); a[1] = 1.0             # 1-indexed a_1..a_k
    t = [None] * (k + 1)
    unc = np.zeros(k + 1); unc[0] = 1.0; Emin = [None] * (k + 1)
    for j in range(1, k):
        t[j] = a[j]
        X = laws[j - 1]
        new = np.zeros(k + 1)
        for x in range(k + 1):
            px = X[x]
            if px == 0: continue
            L = a.copy()
            for r in range(j + 1, k + 1):
                L[r] = a[max(j, r - x)]
            new += px * L
        a = new
        unc = conv_cap(unc, X, k)
        Emin[j] = sum(min(k, s) * unc[s] for s in range(k + 1))
    t[k] = a[k]
    B = sum(t[1:k + 1])
    D = 1 + k * t[k] + sum((t[j] - t[j + 1]) * Emin[j] for j in range(1, k))
    return B, D

def ratio(laws, k):
    B, D = BD_T(laws, k); return B / D

# ---------- families ----------
def pois_laws(y, k):   # y real -> mu = exp(y)
    return [capped_pois(math.exp(min(v, 50)), k) for v in y]

def rich_laws(z, k, n):
    laws = []
    per = n + 1
    for j in range(k - 1):
        zz = z[j * per:(j + 1) * per]
        L = capped_pois(math.exp(min(zz[0], 50)), k)
        for q in zz[1:]:
            p = 1 / (1 + math.exp(-max(-700.0, min(700.0, q))))
            L = conv_cap(L, np.array([1 - p, p] + [0] * (k - 1)), k)
        laws.append(L)
    return laws

def free_laws(z, k):
    laws = []
    for j in range(k - 1):
        zz = z[j * (k + 1):(j + 1) * (k + 1)]
        e = np.exp(zz - zz.max()); laws.append(e / e.sum())
    return laws

def best(f, dim, starts, rng, scale=2.0):
    bv, bx = np.inf, None
    for s in range(starts):
        x0 = rng.normal(0, scale, dim)
        r = minimize(f, x0, method='Nelder-Mead',
                     options={'maxiter': 20000 * dim, 'xatol': 1e-12, 'fatol': 1e-16})
        r = minimize(f, r.x, method='BFGS', options={'gtol': 1e-13})
        if r.fun < bv: bv, bx = r.fun, r.x
    return bv, bx

if __name__ == '__main__':
    rng = np.random.default_rng(12345)
    ks = [int(a) for a in sys.argv[1:]] or [2, 3, 4, 5]
    for k in ks:
        # consistency of the two formulas on random laws
        err = 0
        for _ in range(200):
            laws = [np.random.default_rng(_ + 7 * k).dirichlet(np.ones(k + 1)) for _ in range(k - 1)]
            b1, d1 = BD_T(laws, k); b2, d2 = BD_base(laws, k)
            err = max(err, abs(b1 - b2), abs(d1 - d2))
        print(f'k={k} T-formula vs base-formula max diff on 200 random laws: {err:.2e}')
        fp = lambda y: ratio(pois_laws(y, k), k)
        vp, xp = best(fp, k - 1, 30, rng)
        mus = np.exp(xp)
        # boundary faces: each coordinate 0 or inf, others free
        bnd = np.inf
        for j in range(k - 1):
            for val in (0.0, np.inf):
                def fb(y, j=j, val=val):
                    mu = list(np.exp(np.minimum(y, 50)))
                    mu.insert(j, val)
                    return ratio([capped_pois(m, k) for m in mu], k)
                v, _ = best(fb, k - 2, 6, rng) if k > 2 else (fb(np.array([])), None)
                bnd = min(bnd, v)
        print(f'k={k} POISSON min {vp:.15f} at mu={np.round(mus, 10)} '
              f'cum={np.round(np.cumsum(mus), 10)}; best on boundary faces {bnd:.12f}')
        n = k + 1
        fr = lambda z: ratio(rich_laws(z, k, n), k)
        vr, xr = best(fr, (k - 1) * (n + 1), 25 if k < 5 else 12, rng, scale=3.0)
        print(f'k={k} RICH (Pois + {n} Bernoullis/block) min {vr:.15f}  diff vs Pois {vr - vp:+.3e}')
        ff = lambda z: ratio(free_laws(z, k), k)
        vf, xf = best(ff, (k - 1) * (k + 1), 25 if k < 5 else 12, rng, scale=3.0)
        print(f'k={k} FREE capped laws min {vf:.15f}  diff vs Pois {vf - vp:+.3e}')
        print('   free minimizer laws:', [np.round(L, 6).tolist() for L in free_laws(xf, k)])
        sys.stdout.flush()

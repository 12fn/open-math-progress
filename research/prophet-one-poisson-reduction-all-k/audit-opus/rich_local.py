"""Adversarial local search: start at the Poisson optimum, split part of each
block's mean into n Bernoullis (mean-preserving and not), then minimize over
the full Poisson+Bernoulli family. Also probes 'deterministic shift' starts."""
import sys, math
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ratio import ratio, pois_laws, rich_laws

def logit(p): return math.log(p / (1 - p))

rng = np.random.default_rng(99)
for k in [int(a) for a in sys.argv[1:]]:
    bv, by = np.inf, None
    for s in range(15):
        r = minimize(lambda y: ratio(pois_laws(y, k), k), rng.normal(0, 1, k - 1),
                     method='Nelder-Mead', options={'xatol': 1e-11, 'fatol': 1e-16, 'maxiter': 40000})
        if r.fun < bv: bv, by = r.fun, r.x
    mus = np.exp(by)
    n = k + 1
    f = lambda z: ratio(rich_laws(z, k, n), k)
    worst = np.inf
    trials = 0
    for frac in (0.02, 0.1, 0.3, 0.6, 0.95):
        for rep in range(6):
            z = []
            for mu in mus:
                ps = rng.dirichlet(np.ones(n)) * frac * mu
                ps = np.clip(ps, 1e-6, 0.999)
                z += [math.log(max(1e-9, mu - ps.sum()))] + [logit(p) for p in ps]
            z = np.array(z)
            r = minimize(f, z, method='Nelder-Mead',
                         options={'maxiter': 30000, 'xatol': 1e-12, 'fatol': 1e-16})
            r = minimize(f, r.x, method='BFGS', options={'gtol': 1e-13})
            trials += 1
            worst = min(worst, r.fun)
    # shift-type starts: one sure success in a block plus Poisson
    for j in range(k - 1):
        for c in range(1, k + 1):
            z = []
            for jj, mu in enumerate(mus):
                ps = [0.999999 if (jj == j and i < c) else 1e-4 for i in range(n)]
                z += [math.log(max(1e-6, mu))] + [logit(p) for p in ps]
            r = minimize(f, np.array(z), method='Nelder-Mead',
                         options={'maxiter': 30000, 'xatol': 1e-12, 'fatol': 1e-16})
            trials += 1
            worst = min(worst, r.fun)
    print(f'k={k} Poisson min {bv:.15f}; best of {trials} perturbed rich local searches {worst:.15f}; diff {worst - bv:+.3e}')
    sys.stdout.flush()

"""Adversarial joint minimisation of ||[A,B]|| over realization AND X,Y,t for n=5, columns (0,1),
reporting min commutator against the realization's faithfulness margin. Lemma predicts >0 whenever margin>0."""
import numpy as np, itertools
from scipy.optimize import minimize
from audit_b import cyclic, compress, bloch, faithful_margin
rng = np.random.default_rng(11); n = 5; cols = cyclic(n)
reps = [(c, v) for c, m in enumerate(cols) for v in sorted(m) if v < m[v]]
def build(p):
    u = [[None]*n for _ in range(n+1)]
    for k, (c, v) in enumerate(reps):
        z = p[4*k:4*k+2] + 1j*p[4*k+2:4*k+4]; z = z/np.linalg.norm(z)
        u[v][c] = z; u[cols[c][v]][c] = np.array([-np.conj(z[1]), np.conj(z[0])])
    return u
K = 4*len(reps)
for floor in (0.2, 0.1, 0.05):
    best = (np.inf, None)
    for start in range(3):
        def f(p):
            u = build(p[:K]); mg = faithful_margin(u, n)
            pen = 0 if mg >= floor else 1e3*(floor-mg)
            t = 0.5+0.5*np.tanh(p[K+6]); X = bloch(p[K:K+3]); Y = bloch(p[K+3:K+6])
            A = compress(u, n, {0: X}); B = compress(u, n, {0: np.eye(2)+t*X, 1: Y})
            return np.linalg.norm(A@B-B@A) + pen
        p0 = rng.normal(size=K+7)
        r = minimize(f, p0, method='L-BFGS-B', options={'maxiter': 300})
        mg = faithful_margin(build(r.x[:K]), n)
        if r.fun < best[0]: best = (r.fun, mg)
    print(f"margin floor {floor}: min ||[A,B]|| found {best[0]:.3e} (margin at optimum {best[1]:.3f})", flush=True)

"""Adversarial search over GENERAL row arrays (multi-atom offers supported on the current
continuation marginals), the exact reduced model of proof.md section 1 / general-laws section 4.
Objective: minimise A/D (online/limiting prophet). Any value < rho_k refutes the claim.
Independent implementation: marginal clamp update + exact piecewise threshold integration."""
import sys, numpy as np
from scipy.optimize import minimize

RHO = {2: 0.626901281247150598, 3: 0.685235373087373255, 4: 0.721574382284182718,
       5: 0.747263005853503574}

def qmat(u, k):
    # u in [0,1]^{R x (k-1)} -> monotone rows 0<=q1<=...<=q_{k-1}<=1, q_k=1
    R = u.shape[0]
    q = np.zeros((R, k+1))
    for j in range(1, k):
        q[:, j] = q[:, j-1] + (1-q[:, j-1])*u[:, j-1]
    q[:, k] = 1.0
    return q

def evaluate(q, k):
    """q: rows in BACKWARD insertion order (first row = chronologically just before the prize)."""
    R = q.shape[0]
    a = np.zeros(k+2); a[1] = 1.0  # a[1..k], a[k+1]=0
    hist = []
    for i in range(R):
        hist.append(a.copy())
        new = a.copy()
        for j in range(1, k):
            new[j+1] = a[j+1] + q[i, j]*(a[j]-a[j+1])
        a = new
    A = a[1:k+1].sum()
    bps = np.unique(np.concatenate([h[1:k+1] for h in hist] + [np.array([0.0, 1.0])]))
    bps = bps[(bps >= 0) & (bps <= 1)]
    lo, hi = bps[:-1], bps[1:]
    keep = hi > lo
    lo, hi = lo[keep], hi[keep]
    mid = 0.5*(lo+hi); w = hi-lo
    dist = np.zeros((len(mid), k+1)); dist[:, 0] = 1.0  # last entry = ">=k"
    for i in range(R):
        h = hist[i]
        J = (h[1:k+1][None, :] >= mid[:, None]).sum(1)  # 1..k (x<=1=a1)
        J = np.maximum(J, 1)
        p = q[i, J]
        nd = dist*(1-p)[:, None]
        nd[:, 1:] += dist[:, :-1]*p[:, None]
        nd[:, k] += dist[:, k]*p
        dist = nd
    Emin = (dist*np.arange(k+1)[None, :]).sum(1)
    D = 1 + (w*Emin).sum()
    return A, D

def obj(x, R, k):
    u = 1/(1+np.exp(-x.reshape(R, k-1)))
    A, D = evaluate(qmat(u, k), k)
    return A/D

def block_start(k, n, means):
    rows = []
    for j in range(1, k):
        p = min(0.999, means[j-1]/n)
        for _ in range(n):
            r = np.zeros(k+1); r[j:k] = p; r[k] = 1; rows.append(r)
    for _ in range(k):
        r = np.zeros(k+1); r[k] = 1; rows.append(r)
    return np.array(rows)

def to_x(q, k):
    R = q.shape[0]; u = np.zeros((R, k-1))
    for j in range(1, k):
        den = 1-q[:, j-1]
        u[:, j-1] = np.where(den > 1e-12, (q[:, j]-q[:, j-1])/np.maximum(den, 1e-12), 0.5)
    u = np.clip(u, 1e-6, 1-1e-6)
    return np.log(u/(1-u)).ravel()

if __name__ == '__main__':
    k = int(sys.argv[1]); starts = int(sys.argv[2]); seed = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    best = (9, None)
    for s in range(starts):
        R = int(rng.choice([6, 10, 16, 24, 32, 40]))
        mode = s % 3
        if mode == 0:
            x0 = rng.normal(0, 2, R*(k-1))
        else:
            n = max(1, (R-k)//(k-1))
            means = rng.uniform(0.3, 2.0, k-1)
            q = block_start(k, n, means)
            R = q.shape[0]
            x0 = to_x(q, k)
            if mode == 2:  # perturb into genuinely multi-atom rows
                x0 = x0 + rng.normal(0, 1.5, x0.shape)
        res = minimize(obj, x0, args=(R, k), method='L-BFGS-B', options={'maxiter': 300})
        val = res.fun
        if val < best[0]:
            best = (val, R)
        # measure multi-atom-ness of optimum
        u = 1/(1+np.exp(-res.x.reshape(R, k-1))); q = qmat(u, k)
        atoms = ((np.diff(q[:, :k+1], axis=1) > 1e-4).sum(1) >= 3).sum()
        print(f'start {s} mode {mode} R={R} ratio={val:.10f} gap_to_rho={val-RHO[k]:+.3e} rows_with>=3atoms={atoms}', flush=True)
    print('BEST', best, 'rho', RHO[k], 'gap', best[0]-RHO[k])

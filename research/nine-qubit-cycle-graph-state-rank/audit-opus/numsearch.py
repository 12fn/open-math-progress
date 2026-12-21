"""Numerical search for a rank-R complex CP decomposition of the C9 graph state.
ALS with decaying Tikhonov regularization + LM polish (scipy least_squares).
usage: python numsearch.py R seed seconds mode   (mode: rand | pert)
"""
import sys, time, itertools
import numpy as np
from scipy.optimize import least_squares

n = 9
R = int(sys.argv[1]); seed = int(sys.argv[2]); budget = float(sys.argv[3]); mode = sys.argv[4]
rng = np.random.default_rng(seed)
T = np.zeros((2,)*n)
for x in itertools.product((0, 1), repeat=n):
    T[x] = (-1) ** sum(x[i]*x[(i+1) % n] for i in range(n))
T = T.astype(complex)
NT = np.linalg.norm(T)

def full(F):
    out = F[0]  # 2 x R
    for k in range(1, n):
        m = F[0].shape[1]; out = np.einsum("ar,br->abr", out.reshape(-1, m), F[k]).reshape(-1, m)
    return out.sum(1).reshape((2,)*n)

def unfold(X, k):
    return np.moveaxis(X, k, 0).reshape(2, -1)

def kr(F, k):
    idx = [j for j in range(n) if j != k]
    out = F[idx[0]]
    for j in idx[1:]:
        out = np.einsum('ar,br->abr', out, F[j]).reshape(-1, R)
    return out  # (2^(n-1)) x R, ordering matches unfold

def res(F):
    return np.linalg.norm(full(F) - T) / NT

def als(F, iters, lam0):
    lam = lam0
    for it in range(iters):
        for k in range(n):
            K = kr(F, k)
            G = K.conj().T @ K + lam*np.eye(R)
            F[k] = np.linalg.solve(G, (unfold(T, k) @ K.conj()).T).T
            # balance norms
        norms = np.array([np.linalg.norm(f, axis=0) for f in F])
        g = np.prod(norms, 0) ** (1/n)
        for k in range(n):
            F[k] = F[k] / norms[k] * g
        lam = max(lam*0.9, 1e-12)
    return F

X = np.array(list(itertools.product((0, 1), repeat=n)))  # 512 x n, row-major matches T.ravel()

def jac(F):
    # E[x,k,r] = F[k][x_k, r]
    E = np.stack([F[k][X[:, k], :] for k in range(n)], 1)  # 512 x n x R
    J = np.zeros((2**n, n, 2, R), complex)
    for k in range(n):
        others = np.prod(np.delete(E, k, axis=1), axis=1)  # 512 x R
        for a in (0, 1):
            J[:, k, a, :] = others * (X[:, k] == a)[:, None]
    return J.reshape(2**n, -1)

def lm(F, iters):
    z = np.stack(F).ravel().copy(); mu = 1e-2
    def fz(z): return full(list(z.reshape(n, 2, R)))
    d = (fz(z) - T).ravel(); c = np.vdot(d, d).real
    for it in range(iters):
        J = jac(list(z.reshape(n, 2, R)))
        A = J.conj().T @ J; g = J.conj().T @ d
        while True:
            step = np.linalg.solve(A + mu*np.eye(A.shape[0]), -g)
            z2 = z + step; d2 = (fz(z2) - T).ravel(); c2 = np.vdot(d2, d2).real
            if c2 < c:
                z, d, c = z2, d2, c2; mu = max(mu/3, 1e-15); break
            mu *= 4
            if mu > 1e12: return list(z.reshape(n, 2, R))
        if c < 1e-26: break
    return list(z.reshape(n, 2, R))

# 24-term decomposition (path expansion)
def upper24():
    vec = {'0': np.array([1, 0]), '1': np.array([0, 1]), '+': np.array([1, 1]), '-': np.array([1, -1])}
    rows = [l.split() for l in open('../certs/upper.txt')]
    F = [np.zeros((2, 24), complex) for _ in range(n)]
    for r, (c, w) in enumerate(rows):
        for k in range(n):
            F[k][:, r] = vec[w[k]]
        F[0][:, r] *= int(c)
    return F

U = upper24()
print('24-term residual', res(U), flush=True)
best = 9e9; t0 = time.time(); trial = 0
while time.time() - t0 < budget:
    trial += 1
    if mode == 'rand':
        F = [(rng.standard_normal((2, R)) + 1j*rng.standard_normal((2, R))) for _ in range(n)]
    elif mode == 'pertfull':
        sig = [0.05, 0.2, 0.5, 1.0][trial % 4]
        F = [f.copy()[:, :R] + sig*(rng.standard_normal((2, R)) + 1j*rng.standard_normal((2, R))) for f in U]
    else:
        # drop a random term of the 24 (or merge two) and perturb
        F = [f.copy() for f in U]
        drop = rng.integers(24)
        keep = [j for j in range(24) if j != drop][:R]
        F = [f[:, keep] + 0.3*(rng.standard_normal((2, R)) + 1j*rng.standard_normal((2, R))) for f in F]
    F = als(F, 400, 1e-1)
    if not np.isfinite(res(F)): continue
    r1 = res(F)
    if r1 < 0.5:
        F = lm(F, 300)
    r2 = res(F)
    if r2 < best:
        best = r2
        np.save(f'best_R{R}_{mode}_{seed}.npy', np.stack(F))
    print(f'trial {trial} als {r1:.4e} final {r2:.4e} best {best:.4e} t={time.time()-t0:.0f}', flush=True)
print('BEST', R, mode, seed, best, 'abs', best*NT)

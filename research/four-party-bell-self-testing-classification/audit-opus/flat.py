# Refined analysis of the flat rows 24 and 383 and the continuous rows.
import numpy as np, sys
from scipy.optimize import minimize
from indep import beta, Pval, negabs2, grad, hess5, S

def polish(b, x):
    # Nelder-Mead/Newton-free polishing: many BFGS restarts with tight tolerance
    for _ in range(5):
        r = minimize(negabs2, x, args=(b,), jac=grad, method='BFGS', options={'gtol': 1e-15, 'maxiter': 10000})
        x = r.x
    return np.mod(x + np.pi, 2*np.pi) - np.pi, np.sqrt(-r.fun)

def scan(N, starts=2000, tol=1e-6, seed=1):
    b = beta(N); rng = np.random.default_rng(seed)
    pts = []
    for _ in range(starts):
        x, v = polish(b, rng.uniform(-np.pi, np.pi, 4)); pts.append((v, x))
    M = max(v for v, _ in pts)
    mx = [x for v, x in pts if v > M - 1e-10]
    # coarse cluster at 0.05 radius on the torus
    cl = []
    for x in mx:
        z = np.exp(1j*x)
        for c in cl:
            if np.max(np.abs(np.exp(1j*c[0]) - z)) < 0.05: c[1].append(x); break
        else: cl.append([x, [x]])
    print(f'N={N} M={M:.12f} near-max points={len(mx)} coarse clusters={len(cl)}')
    for c in cl:
        arr = np.array(c[1]); cen = np.angle(np.mean(np.exp(1j*arr), axis=0))
        spread = np.max(np.abs(np.angle(np.exp(1j*(arr - cen)))))
        p = Pval(b, cen); H, _ = hess5(b, cen); ev = np.linalg.eigvalsh(H)
        print('  centre', np.round(cen/np.pi, 6), '(units of pi)', 'n', len(arr), 'spread', round(float(spread), 4),
              '|P|', round(float(abs(p)), 12), 'eig', np.round(ev, 6))

if __name__ == '__main__':
    for N in map(int, sys.argv[1:]): scan(N)

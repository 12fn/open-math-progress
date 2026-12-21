# audit2 adversarial search for instances with V/P < rho (lower-half counterexample hunt).
# Own code: generic Bellman DP for V (eq. 2 is NOT assumed, we use max(V_j, w+V_{j-1})),
# layer-cake for P = E[top-3 sum] of independent offers.
import sys, math, random
import numpy as np
from fractions import Fraction
from multiprocessing import Pool
from scipy.optimize import minimize
RHO = 0.6852353730873732553

def V_of(inst):
    """inst: list of offers in arrival order; offer = list of (value, prob), rest is 0."""
    W = [0.0]*4
    for off in reversed(inst):
        rest = 1-sum(p for _, p in off)
        new = [0.0]*4
        for r in range(1, 4):
            e = rest*W[r]
            for x, p in off:
                e += p*max(W[r], x+W[r-1])
            new[r] = e
        W = new
    return W[3]

def P_of(inst):
    levels = sorted({x for off in inst for x, _ in off if x > 0})
    tot = 0.0; prev = 0.0
    for y in levels:
        pm = [1.0, 0, 0, 0]
        for off in inst:
            q = sum(p for x, p in off if x >= y)
            if q == 0: continue
            pm = [pm[0]*(1-q), pm[1]*(1-q)+pm[0]*q, pm[2]*(1-q)+pm[1]*q, pm[3]+pm[2]*q]
        tot += (y-prev)*(pm[1]+2*pm[2]+3*pm[3]); prev = y
    return tot

def ratio(inst):
    P = P_of(inst)
    return V_of(inst)/P if P > 1e-300 else 9.0

def decode(theta, n, s):
    inst = []
    th = theta.reshape(n, s, 2)
    for i in range(n):
        lv = th[i, :, 0]; lp = th[i, :, 1]
        ex = np.exp(np.append(lp, 0.0) - max(np.max(lp), 0.0))
        pr = ex/ex.sum()
        inst.append([(float(math.exp(min(lv[k], 40))), float(pr[k])) for k in range(s)])
    return inst

def run_small(seed):
    rng = np.random.default_rng(seed)
    n = int(rng.integers(3, 9)); s = int(rng.integers(2, 5))
    best = (9, None)
    for rep in range(6):
        th0 = rng.normal(0, 2, size=n*s*2)
        if rep % 2: th0[0::2] = np.sort(th0[0::2])*3   # heavy-tailed value spreads
        f = lambda th: ratio(decode(th, n, s))
        res = minimize(f, th0, method='Nelder-Mead', options={'maxiter': 6000, 'xatol': 1e-9, 'fatol': 1e-12})
        res = minimize(f, res.x, method='Powell', options={'maxiter': 20000})
        if res.fun < best[0]: best = (res.fun, decode(res.x, n, s))
    return best[0], n, s, best[1]

# ---- block family: arbitrary-order blocks of many tiny Bernoullis (approach the Poisson regime) ----
def block_ratio(params, nb, N=600):
    # params: per block (log price, log intensity), plus log sure price, number of sure offers 3
    inst = []
    sure = math.exp(max(min(params[0], 30.0), -30.0))
    inst += [[(sure, 1.0)]]*3
    for k in range(nb):
        v = math.exp(max(min(params[1+2*k], 30.0), -30.0)); lam = math.exp(max(min(params[2+2*k], 4.0), -30.0))
        p = min(lam/N, 0.999)
        inst += [[(v, p)]]*N
    return inst

def V_P_blocks(inst):
    # compress identical consecutive offers for P via counts (P_of is O(levels*n): fine for n~4000)
    return V_of(inst), P_of(inst)

def run_blocks(seed):
    rng = np.random.default_rng(1000+seed)
    nb = int(rng.integers(2, 6))
    best = (9, None)
    for rep in range(3):
        th0 = np.concatenate([[rng.normal(-0.5, 0.3)], np.column_stack([rng.normal(0, 1.5, nb), rng.normal(0, 1, nb)]).ravel()])
        def f(th):
            inst = block_ratio(th, nb, N=300)
            V, P = V_P_blocks(inst)
            return V/P
        res = minimize(f, th0, method='Nelder-Mead', options={'maxiter': 1500, 'fatol': 1e-10})
        if res.fun < best[0]: best = (res.fun, res.x)
    return best[0], nb, list(best[1])

if __name__ == '__main__':
    mode = sys.argv[1]
    with Pool(4) as pool:
        if mode == 'small':
            out = pool.map(run_small, range(int(sys.argv[2])))
            out.sort(key=lambda t: t[0])
            for r, n, s, inst in out[:5]:
                print('ratio %.10f n=%d s=%d' % (r, n, s)); print('   ', [[(round(x, 4), round(p, 4)) for x, p in o] for o in inst])
        else:
            out = pool.map(run_blocks, range(int(sys.argv[2])))
            out.sort(key=lambda t: t[0])
            for r, nb, th in out[:5]:
                print('ratio %.10f nb=%d params=%s' % (r, nb, [round(t, 4) for t in th]))
    print('rho =', RHO)

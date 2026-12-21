# Independent audit: orbits, numerical maximum sets, Hessian ranks.
# Written from scratch by the auditor; does not import any project code.
import itertools, json, sys
import numpy as np
from scipy.optimize import minimize

def bit(N, u): return (N >> u) & 1
def perm_u(u, p):  # permute 4 bits of u: new bit i = old bit p[i]
    return sum(((u >> p[i]) & 1) << i for i in range(4))

def gens():
    gs = []
    for e in range(4):
        gs.append(lambda f, e=e: [f[u ^ (1 << e)] for u in range(16)])
        gs.append(lambda f, e=e: [f[u] * (-1) ** ((u >> e) & 1) for u in range(16)])
    gs.append(lambda f: [-x for x in f])
    for i in range(3):
        p = list(range(4)); p[i], p[i+1] = p[i+1], p[i]
        gs.append(lambda f, p=tuple(p): [f[perm_u(u, p)] for u in range(16)])
    return gs

def word(f): return sum(1 << u for u in range(16) if f[u] == -1)
def fvec(N): return [(-1) ** bit(N, u) for u in range(16)]

def orbits():
    seen = {}; G = gens(); out = {}
    for N in range(1 << 16):
        if N in seen: continue
        orb = {N}; stack = [N]
        while stack:
            M = stack.pop(); f = fvec(M)
            for g in G:
                W = word(g(f))
                if W not in orb: orb.add(W); stack.append(W)
        for W in orb: seen[W] = N
        out[N] = len(orb)
    return out

S = np.array([[(s >> i) & 1 for i in range(4)] for s in range(16)], float)
def beta(N):
    f = np.array(fvec(N), float)
    H = np.array([[(-1) ** bin(s & u).count('1') for u in range(16)] for s in range(16)], float)
    return H @ f / 16

def Pval(b, th): return np.sum(b * np.exp(1j * (S @ th)))
def negabs2(th, b):
    p = Pval(b, th); return -(p.real**2 + p.imag**2)
def grad(th, b):
    e = b * np.exp(1j * (S @ th)); p = e.sum()
    dp = 1j * (S.T @ e)
    return -2 * np.real(np.conj(p) * dp)

def hess5(b, th):
    p = Pval(b, th); t0 = -np.angle(p)
    full = np.concatenate([[t0], th])
    Q = np.hstack([np.ones((16, 1)), S])
    w = b * np.cos(Q @ full)
    return -(Q.T * w) @ Q, np.abs(p)  # Hessian of Z (negative semidef at max)

def analyse(N, starts=3000, seed=0):
    b = beta(N); rng = np.random.default_rng(seed)
    best = 0; pts = []
    for _ in range(starts):
        x0 = rng.uniform(-np.pi, np.pi, 4)
        r = minimize(negabs2, x0, args=(b,), jac=grad, method='BFGS', options={'gtol': 1e-13})
        v = -r.fun
        pts.append((v, r.x))
        best = max(best, v)
    M = np.sqrt(best)
    mx = [np.mod(x + np.pi, 2*np.pi) - np.pi for v, x in pts if v > best - 1e-9]
    # cluster
    cl = []
    for x in mx:
        z = np.exp(1j * x)
        for c in cl:
            if np.max(np.abs(np.exp(1j*c[0]) - z)) < 1e-5: c[1] += 1; break
        else: cl.append([x, 1])
    info = []
    for x, cnt in cl:
        Hm, _ = hess5(b, x)
        ev = np.linalg.eigvalsh(Hm)
        rank = int(np.sum(np.abs(ev) > 1e-6))
        axis = [bool(abs(np.sin(xi)) < 1e-5) for xi in x]
        info.append(dict(theta=[round(float(t), 6) for t in x], hits=cnt, rank=rank, axis=axis))
    return M, info, len(mx)

if __name__ == '__main__':
    orb = orbits()
    print('n orbits', len(orb), 'total', sum(orb.values()))
    json.dump(orb, open('orbits.json', 'w'))
    reps = [int(a) for a in sys.argv[1:]] or sorted(orb)
    for N in reps:
        M, info, nmax = analyse(N)
        ranks = sorted(set(i['rank'] for i in info))
        anyaxis = any(any(i['axis']) for i in info)
        print(f'N={N} size={orb.get(N)} M={M:.10f} clusters={len(info)} ranks={ranks} axis_at_some_max={anyaxis}')
        if len(info) <= 6:
            for i in info: print('   ', i)
        sys.stdout.flush()

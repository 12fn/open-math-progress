"""Referee audit of the complete Werner-Wolf four-site table.
Written from scratch; imports nothing from the grind folder.
Modes:  orbits | bnb N | npa N | alg
"""
import itertools, sys, json, time
import numpy as np

n = 4
import os
TOLS = [float(t) for t in os.environ.get("TOLS", "1e-6,1e-5,1e-4,1e-3").split(",")]
ROWS = [0, 15, 60, 105, 857, 1632, 3, 6, 301, 25, 27, 30, 363, 367, 281, 282, 303, 1, 7, 22,
        24, 300, 317, 318, 383, 831, 854, 874, 1647, 283, 286, 280, 319, 23, 278, 287, 360, 279, 6014]
# claimed classes: centre, g ascending coefficients, members
CLAIM = [
 ("1.000000000000", [-1, 1], [0]),
 ("1.414213562373", [-2, 1], [15, 60, 105, 857, 1632]),
 ("1.666666666667", [-25, 9], [3, 6, 301]),
 ("1.732050807569", [-3, 1], [25, 27, 30, 363, 367]),
 ("1.818609779183", [128, -128, 27], [281, 282, 303]),
 ("1.842767429286", [1152, -1504, 343], [1]),
 ("1.932428587168", [-119072, 167528, -74133, 10125], [7, 22]),
 ("2.000000000000", [-4, 1], [24, 300, 317, 318, 383, 831, 854, 874, 1647]),
 ("2.078180854211", [-128, -192, 47, 1], [283, 286]),
 ("2.138892862171", [238144, -156144, 28586, -1847, 125], [280, 319]),
 ("2.236067977500", [-5, 1], [23, 278]),
 ("2.325660809285", [-4, 60, -38, 5], [287, 360]),
 ("2.555772416985", [-128, 0, 3], [279]),
 ("2.828427124746", [-8, 1], [6014]),
]

def beta_of(N):
    f = [(-1) ** ((N >> j) & 1) for j in range(16)]
    return np.array([sum(f[j] * (-1) ** bin(j & s).count("1") for j in range(16)) / 16 for s in range(16)])

# ---------------- orbits ----------------
def gens():
    out = []
    for i in range(n):  # translation j -> j ^ e_i
        out.append(lambda g, i=i: sum(((g >> (j ^ (1 << i))) & 1) << j for j in range(16)))
        mask = sum(1 << j for j in range(16) if (j >> i) & 1)  # character
        out.append(lambda g, m=mask: g ^ m)
    out.append(lambda g: g ^ 0xFFFF)
    for i in range(n - 1):  # adjacent site swap
        def sw(g, i=i):
            r = 0
            for j in range(16):
                a, b = (j >> i) & 1, (j >> (i + 1)) & 1
                jj = j & ~((1 << i) | (1 << (i + 1))) | (b << i) | (a << (i + 1))
                r |= ((g >> j) & 1) << jj
            return r
        out.append(sw)
    return out

def orbits():
    G = gens()
    seen = {}
    reps = []
    for w in range(1 << 16):
        if w in seen: continue
        orb = {w}; fr = [w]
        while fr:
            x = fr.pop()
            for g in G:
                y = g(x)
                if y not in orb:
                    orb.add(y); fr.append(y)
        for y in orb: seen[y] = w
        reps.append((w, len(orb), any(perm_inv(y) for y in orb)))
    return reps

def perm_inv(g):
    w = {}
    for j in range(16):
        if w.setdefault(bin(j).count("1"), (g >> j) & 1) != (g >> j) & 1: return False
    return True

# ---------------- branch and bound ----------------
def fourier_sq(beta):
    c = {}
    for s in range(16):
        for t in range(16):
            k = tuple(((s >> i) & 1) - ((t >> i) & 1) for i in range(n))
            c[k] = c.get(k, 0) + beta[s] * beta[t]
    return np.array(list(c.keys()), float), np.array(list(c.values()))

def Pval(beta, th):
    z = np.exp(1j * np.asarray(th))
    return sum(beta[s] * np.prod([z[i] if (s >> i) & 1 else 1 for i in range(n)]) for s in range(16))

def bnb(beta, best0, x0, tol, cap=5e7):
    ks, cs = fourier_sq(beta)
    K2 = 0.5 * (np.abs(cs) * np.abs(ks).sum(1) ** 2).sum()
    def evalf(th):
        ph = th @ ks.T
        return (np.cos(ph) * cs).sum(1), -(np.sin(ph) * cs) @ ks
    m = 12; w = np.pi / m
    ax = (np.arange(2 * m) * 2 + 1) * w
    stack = [(np.array(list(itertools.product(ax, repeat=4))), w)]
    best, bx = best0, x0
    offs = np.array(list(itertools.product([-0.5, 0.5], repeat=4)))
    evals = 0
    while stack:
        C, W = stack.pop()
        f, g = evalf(C)
        evals += len(C)
        if evals > cap: return None, None, evals
        i = f.argmax()
        if f[i] > best: best, bx = f[i], C[i]
        ub = f + np.abs(g).sum(1) * W + K2 * W ** 2 + 1e-12
        C = C[ub > best + tol]
        if not len(C): continue
        C = (C[:, None, :] + offs[None, :, :] * W).reshape(-1, 4)
        for j in range(0, len(C), 100000):
            stack.append((C[j:j + 100000], W / 2))
    return best, bx, evals

def run_bnb(N):
    from scipy.optimize import minimize
    beta = beta_of(N)
    rng = np.random.default_rng(N + 7)
    bv, bx = -1, None
    for _ in range(60):
        r = minimize(lambda th: -abs(Pval(beta, th)) ** 2, rng.uniform(0, 2 * np.pi, 4), method="BFGS")
        if -r.fun > bv: bv, bx = -r.fun, r.x
    for tol in TOLS:
        t0 = time.time()
        best, x, ev = bnb(beta, bv, bx, tol)
        if best is not None:
            return dict(N=N, local=float(np.sqrt(bv)), best2=float(best), ub2=float(best + tol), tol=tol,
                        M=float(np.sqrt(best)), Mub=float(np.sqrt(best + tol)), x=[float(t) for t in x],
                        evals=int(ev), secs=round(time.time() - t0, 1))
    return dict(N=N, failed=True)

# ---------------- NPA 1+AB ----------------
def run_npa(N):
    import cvxpy as cp
    beta = beta_of(N)
    def red(w):
        o = []
        for x in w:
            if o and o[-1] == x: o.pop()
            else: o.append(x)
        return tuple(o)
    def key(u, v):
        ws = tuple(red(([u[p]] if p in u else []) + ([v[p]] if p in v else [])) for p in range(n))
        return min(ws, tuple(tuple(reversed(w)) for w in ws))
    mons = [dict()] + [{p: x} for p in range(n) for x in (0, 1)]
    for ps in itertools.combinations(range(n), 2):
        for xs in itertools.product((0, 1), repeat=2): mons.append(dict(zip(ps, xs)))
    L = len(mons); keys = {}
    K = [[keys.setdefault(key(mons[i], mons[j]), len(keys)) for j in range(L)] for i in range(L)]
    y = cp.Variable(len(keys)); G = cp.Variable((L, L), symmetric=True)
    cons = [G >> 0, y[keys[key({}, {})]] == 1]
    cons += [G[i, j] == y[K[i][j]] for i in range(L) for j in range(i, L)]
    obj = sum(beta[s] * y[keys[key({0: s & 1, 1: (s >> 1) & 1}, {2: (s >> 2) & 1, 3: (s >> 3) & 1})]] for s in range(16))
    pr = cp.Problem(cp.Maximize(obj), cons)
    pr.solve(solver="SCS", eps=1e-9, max_iters=300000)
    return dict(N=N, npa=float(pr.value), size=L)

# ---------------- algebra ----------------
def alg():
    import sympy as sp, mpmath as mp
    mp.mp.dps = 60
    T, X = sp.symbols("T X")
    out = []
    for centre, g, mem in CLAIM:
        gp = sp.Poly(list(reversed(g)), T)
        gx = sp.Poly(gp.as_expr().subs(T, X ** 2), X)
        roots = sorted(float(r) for r in gx.nroots(n=40) if r.is_real and r > 0)
        c = float(centre)
        close = [r for r in sp.Poly(gx).nroots(n=40) if r.is_real and abs(r - sp.Rational(centre)) < sp.Rational(5, 10 ** 13)]
        out.append(dict(centre=centre, g=g, members=mem, g_irred=bool(gp.is_irreducible), gX2_irred=bool(gx.is_irreducible),
                        primitive=sp.gcd_list(g) == 1, pos_roots=roots, n_in_window=len(close),
                        root=str(sp.N(close[0], 30)) if close else None,
                        largest=bool(close) and abs(float(close[0]) - roots[-1]) < 1e-12))
    return out

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "orbits":
        reps = orbits()
        print("number of orbits", len(reps), "sizes sum", sum(r[1] for r in reps))
        print(json.dumps([[r[0], r[1], r[2]] for r in reps]))
        print("claimed rows == orbit minima:", sorted(ROWS) == sorted(r[0] for r in reps))
    elif mode == "bnb":
        print(json.dumps(run_bnb(int(sys.argv[2]))), flush=True)
    elif mode == "npa":
        print(json.dumps(run_npa(int(sys.argv[2]))), flush=True)
    elif mode == "alg":
        for r in alg(): print(json.dumps(r))

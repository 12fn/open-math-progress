"""Independent NPA relaxations (real moment matrices) for the four rows.
Levels: '1+AB' (1, single ops, all two-party products) and '1+AB+ABC'."""
import itertools, sys
import numpy as np, cvxpy as cp

ROWS = {22: 1.932428587168, 279: 2.555772416985, 319: 2.138892862171, 360: 2.325660809285}
n = 4

def beta_of(N):
    f = [(-1) ** ((N >> j) & 1) for j in range(16)]
    return [sum(f[j] * (-1) ** bin(j & s).count("1") for j in range(16)) / 16 for s in range(16)]

def reduce_word(w):
    out = []
    for x in w:
        if out and out[-1] == x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)

def key(u, v):
    # u, v: dict party -> setting (one op per party). Moment of u^dagger v.
    words = []
    for p in range(n):
        w = []
        if p in u: w.append(u[p])
        if p in v: w.append(v[p])
        words.append(reduce_word(w))
    words = tuple(words)
    adj = tuple(tuple(reversed(w)) for w in words)
    return min(words, adj)

def monomials(level):
    mons = [dict()]
    mons += [{p: x} for p in range(n) for x in (0, 1)]
    sizes = [2] if level == "1+AB" else [2, 3]
    for k in sizes:
        for ps in itertools.combinations(range(n), k):
            for xs in itertools.product((0, 1), repeat=k):
                mons.append(dict(zip(ps, xs)))
    return mons

def solve(N, level, solver):
    beta = beta_of(N)
    mons = monomials(level)
    L = len(mons)
    keys = {}
    K = np.empty((L, L), dtype=object)
    for i in range(L):
        for j in range(L):
            k = key(mons[i], mons[j])
            K[i, j] = keys.setdefault(k, len(keys))
    y = cp.Variable(len(keys))
    G = cp.Variable((L, L), symmetric=True)
    cons = [G >> 0]
    # tie entries
    idx_first = {}
    for i in range(L):
        for j in range(i, L):
            k = K[i, j]
            cons.append(G[i, j] == y[k])
    ident = keys[tuple(() for _ in range(n))]
    cons.append(y[ident] == 1)
    obj = 0
    for s in range(16):
        k = key({0: s & 1, 1: (s >> 1) & 1}, {2: (s >> 2) & 1, 3: (s >> 3) & 1})
        assert k in keys
        obj = obj + beta[s] * y[keys[k]]
    prob = cp.Problem(cp.Maximize(obj), cons)
    kw = dict(eps=1e-9, max_iters=200000) if solver == "SCS" else {}
    prob.solve(solver=solver, **kw)
    return prob.value, L

for N, M in ROWS.items():
    for level in ("1+AB", "1+AB+ABC"):
        for solver in ("CLARABEL", "SCS"):
            v, L = solve(N, level, solver)
            print(f"row {N:3d} level {level:9s} size {L:3d} {solver:8s}: SDP bound {v:.10f}  closed {M:.10f}  diff {v-M:+.2e}", flush=True)

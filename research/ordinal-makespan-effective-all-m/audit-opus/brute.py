"""Independent brute force for ordinal makespan (audit).

V_m,H(S) = max sum_{j in S} p_j over sorted p_1>=...>=p_H>=0 packable in m unit bins.
Computed by a MILP (scipy/HiGHS) with explicit assignment; no use of the grind's code.
A word's exact worst ratio over all inputs of length <= H is max_i V(S_i).
"""
import numpy as np
from fractions import Fraction as Q
from functools import lru_cache
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def V(m, H, S):
    """S: tuple of weights of length H (0/1 indicator or reals). Returns max sum S_j p_j."""
    if not any(S):
        return 0.0
    # vars: p[0..H-1], x[j,l], w[j,l]
    nP, nX = H, H * m
    n = nP + 2 * nX
    xi = lambda j, l: nP + j * m + l
    wi = lambda j, l: nP + nX + j * m + l
    c = np.zeros(n)
    for j in range(H):
        c[j] = -float(S[j])
    rows = []
    lb, ub = [], []
    A = lil_matrix((H - 1 + H + m + H * m + H, n))
    r = 0
    for j in range(H - 1):  # p_j - p_{j+1} >= 0
        A[r, j] = 1; A[r, j + 1] = -1; lb.append(0); ub.append(np.inf); r += 1
    for j in range(H):  # sum_l x = 1
        for l in range(m):
            A[r, xi(j, l)] = 1
        lb.append(1); ub.append(1); r += 1
    for l in range(m):  # bin capacity
        for j in range(H):
            A[r, wi(j, l)] = 1
        lb.append(-np.inf); ub.append(1); r += 1
    for j in range(H):  # w <= x
        for l in range(m):
            A[r, wi(j, l)] = 1; A[r, xi(j, l)] = -1
            lb.append(-np.inf); ub.append(0); r += 1
    for j in range(H):  # p_j = sum_l w
        A[r, j] = 1
        for l in range(m):
            A[r, wi(j, l)] = -1
        lb.append(0); ub.append(0); r += 1
    integ = np.zeros(n); integ[nP:nP + nX] = 1
    lo = np.zeros(n); hi = np.ones(n)
    lo[xi(0, 0)] = 1  # symmetry: largest job in bin 0
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lb, ub), integrality=integ,
               bounds=Bounds(lo, hi), options={"mip_rel_gap": 1e-12, "presolve": True})
    assert res.status == 0, res.message
    return -res.fun

def rat(x, den=5000):
    return Q(x).limit_denominator(den)

def rgs_words(m, H):
    """Restricted growth strings: words up to machine permutation."""
    def rec(w, used):
        if len(w) == H:
            yield tuple(w); return
        for i in range(min(used + 1, m)):
            w.append(i); yield from rec(w, max(used, i + 1)); w.pop()
    yield from rec([], 0)

def RmH(m, H):
    cache = {}
    def v(S):
        if S not in cache:
            cache[S] = V(m, H, S)
        return cache[S]
    best, bw = None, None
    for w in rgs_words(m, H):
        val = 0.0
        for i in range(m):
            S = tuple(int(a == i) for a in w)
            val = max(val, v(S))
            if best is not None and val >= best - 1e-12:
                break
        if best is None or val < best - 1e-12:
            best, bw = val, w
    return best, bw

def word_ratio(m, w):
    """Exact worst ratio of word w (0-based labels) over inputs of length <= len(w)."""
    H = len(w)
    return max(V(m, H, tuple(int(a == i) for a in w)) for i in range(m)), \
           [V(m, H, tuple(int(a == i) for a in w)) for i in range(m)]

def opt_makespan(m, p):
    """Exact offline makespan (MILP) for explicit sizes p."""
    n = len(p)
    nv = n*m + 1
    c = np.zeros(nv); c[-1] = 1
    A = lil_matrix((n + m, nv)); lb=[]; ub=[]
    for j in range(n):
        for l in range(m): A[j, j*m+l] = 1
        lb.append(1); ub.append(1)
    for l in range(m):
        for j in range(n): A[n+l, j*m+l] = p[j]
        A[n+l, -1] = -1; lb.append(-np.inf); ub.append(0)
    integ = np.ones(nv); integ[-1] = 0
    lo = np.zeros(nv); hi = np.ones(nv); hi[-1] = np.inf
    lo[0] = 1
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lb, ub), integrality=integ,
               bounds=Bounds(lo, hi), options={"mip_rel_gap": 1e-9, "time_limit": 10})
    if res.status == 0:
        return res.fun
    # time limit: return a valid LOWER bound on OPT (conservative for ratio upper checks)
    return max(res.mip_dual_bound, sum(p) / m, max(p))

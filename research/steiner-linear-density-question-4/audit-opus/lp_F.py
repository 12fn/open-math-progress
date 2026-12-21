"""Independent recomputation of F(m,k) (audit-opus).

F(m,k)=1 iff b (b_ii=1, b_ij=2) is a nonnegative combination of columns
E_ij+E_il+E_jl over multisets i<=j<=l with l-i>=k.
Phase-1 LP with HiGHS: minimise L1 infeasibility. Report the optimum so that
near-boundary ambiguity is visible.  Also records a_m = max feasible k.
"""
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, hstack, identity


def pid(i, j, m):
    if i > j:
        i, j = j, i
    return i * m + j  # dense index, compressed later


def build(m, k):
    idx = {}
    for i in range(m):
        for j in range(i, m):
            idx[(i, j)] = len(idx)
    rows, cols, vals = [], [], []
    c = 0
    for i in range(m):
        for l in range(i + k, m):
            for j in range(i, l + 1):
                for (a, b) in ((i, j), (i, l), (j, l)):
                    rows.append(idx[(a, b)]); cols.append(c); vals.append(1.0)
                c += 1
    d = len(idx)
    A = coo_matrix((vals, (rows, cols)), shape=(d, c)).tocsr()
    b = np.array([1.0 if a == bb else 2.0 for (a, bb) in idx], dtype=float)
    return A, b, c, d


def infeas(m, k):
    if k <= 0:
        return 0.0
    if k >= m:
        return float('inf')
    A, b, c, d = build(m, k)
    I = identity(d, format='csr')
    M = hstack([A, I, -I]).tocsr()
    cost = np.concatenate([np.zeros(c), np.ones(2 * d)])
    r = linprog(cost, A_eq=M, b_eq=b, bounds=(0, None), method='highs')
    assert r.status == 0, r.message
    return r.fun


if __name__ == '__main__':
    ms = [int(x) for x in sys.argv[1:]] or [2, 4, 8, 16, 32]
    q = 0
    for m in ms:
        # scan k around 2q
        res = {}
        for k in range(max(1, 2 * q - 2), min(m, 2 * q + 4)):
            res[k] = infeas(m, k)
        feas = [k for k, v in res.items() if v < 1e-7]
        a = max(feas) if feas else 0
        print(f"m={m} a_m={a} e={a-2*q} infeas={ {k: round(v, 9) for k, v in res.items()} }",
              flush=True)
        q = a

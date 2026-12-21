#!/usr/bin/env python3
"""Re-derive the 8-state matrices from proof.md Sec. 3, check them against (a) brute-force graph
counts from audit.py's own constructor and (b) the paper's 9x9 matrices, then recompute every
margin in the Sec. 4 local-comparison table and the Sec. 6 runner-up table."""
import itertools, sys
import numpy as np
sys.path.insert(0, '.')
from audit import build, edge_list, enum_edge_order, PM, x

ST = ['MM', 'MU', 'MR', 'UM', 'UR', 'RM', 'RU', 'RR']
IDX = {'M': 0, 'U': 1, 'R': 2}
H = np.array([[0, 1, 1], [0, 0, 1], [1, 0, 0]], dtype=object)


def mpow(M, k):
    R = np.eye(M.shape[0], dtype=object)
    for _ in range(k):
        R = R.dot(M)
    return R


def T(t):
    Ht, Hb = mpow(H, t), mpow(H, 4 - t)
    L = np.zeros((8, 8), dtype=object)
    for a, s in enumerate(ST):
        for b, r in enumerate(ST):
            L[a, b] = Ht[IDX[s[0]], IDX[r[0]]] * Hb[IDX[s[1]], IDX[r[1]]]
    E = np.eye(8, dtype=object)
    E[ST.index('RR'), ST.index('MM')] += 1
    return L.dot(E)


M8 = {'A': T(2), 'B': T(1), 'C': T(3)}
Pm = np.zeros((8, 8), dtype=object)
for a, s in enumerate(ST):
    Pm[a, ST.index(s[::-1])] = 1
M8['D'] = M8['B'].dot(Pm)
assert (Pm.dot(M8['A']).dot(Pm) == M8['A']).all() and (Pm.dot(M8['B']).dot(Pm) == M8['C']).all()
PI = {k: np.array([[int(e.subs(x, 1)) for e in row] for row in M.tolist()], dtype=object)
      for k, M in PM.items()}


def prod(w, Ms=M8, n=8):
    R = np.eye(n, dtype=object)
    for c in w:
        R = R.dot(Ms[c])
    return R


def tr(M):
    return int(sum(M[i, i] for i in range(M.shape[0])))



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


# (a) 8-state trace == brute-force graph count == paper 9x9 trace, all words h=3..6
for h in range(3, 6):
    for t in itertools.product('ABC', repeat=h):
        w = ''.join(t)
        G, _ = build(w)
        n, edges = edge_list(G)
        hist, _ = enum_edge_order(n, edges)
        z = sum(hist.values())
        assert tr(prod(w)) == z == tr(prod(w, PI, 9)), (w, z, tr(prod(w)), tr(prod(w, PI, 9)))
    print(f'h={h}: 8-state trace = brute force = paper 9x9 trace for all {3**h} words', flush=True)
# extra agreement 8-state vs paper 9x9 for all words h=7..10
for h in range(7, 11):
    for t in itertools.product('ABC', repeat=h):
        w = ''.join(t)
        assert tr(prod(w)) == tr(prod(w, PI, 9)), w
    print(f'h={h}: 8-state trace = paper 9x9 trace for all {3**h} words', flush=True)


def expand(pat, alph):
    pools = [alph[c] if c in alph else [c] for c in pat]
    return [''.join(p) for p in itertools.product(*pools)]


AL = {'*': 'ABC', '+': 'BC', '?': 'BD'}
rows = [('***', 'AA', 'BB', '***', 729, 12), ('***', 'AA', 'BC', '****', 2187, 34),
        ('**A', 'A', 'B', 'A**', 81, 13), ('****', 'ABA', 'BBB', '****', 6561, 447),
        ('**++', 'AB', 'BB', '+****', 5832, 18), ('????', 'DD', 'BB', '?????', 512, 44),
        ('???B', 'D', 'B', 'B????', 128, 84)]
swap = str.maketrans('BC', 'CB')
for k, (U, p, q, V, npairs, margin) in enumerate(rows, 1):
    us, vs = expand(U, AL), expand(V, AL)
    variants = [(p, q, us, vs)]
    if k <= 5:
        variants.append((p.translate(swap), q.translate(swap), [u.translate(swap) for u in us],
                         [v.translate(swap) for v in vs]))
    res = []
    for pp, qq, uu, vv in variants:
        m = min(int((prod(u + pp + v) - prod(u + qq + v)).min()) for u in uu for v in vv)
        res.append(m)
    print(f'row {k}: pairs {len(us)*len(vs)} (claimed {npairs}); min entry margin {res} (claimed {margin})',
          'OK' if len(us) * len(vs) == npairs and res[0] == margin and min(res) > 0 else 'FAIL', flush=True)

# Sec 6 extra comparisons
for fl, a, b, mg in [('AAA', 'AB', 'BB', 24), ('AAA', 'AB', 'BC', 33), ('BBB', 'ABA', 'BBC', 306),
                     ('BBBBB', 'A', 'C', 942)]:
    m = int((prod(fl + a + fl) - prod(fl + b + fl)).min())
    print(f'runner {fl}|{a}>{b}|{fl}: margin {m} (claimed {mg})', 'OK' if m == mg else 'FAIL', flush=True)

# Sec 6 f(X,Y) table
D, B = M8['D'], M8['B']
L = mpow(B, 8)
def f(X, Y):
    return tr(D.dot(X).dot(D).dot(Y)) - tr(D.dot(D).dot(X).dot(Y))
m1 = min(f(mpow(B, p), mpow(B, q)) for p in range(1, 16) for q in range(p, 16) if p + q >= 9)
def unit(i, j):
    E = np.zeros((8, 8), dtype=object); E[i, j] = 1; return L.dot(E).dot(L)
m2 = min(f(mpow(B, p), unit(i, j)) for p in range(1, 16) for i in range(8) for j in range(8))
units = {(i, j): unit(i, j) for i in range(8) for j in range(8)}
m3 = min(f(units[a], units[b]) for a in units for b in units)
print('f-table minima', m1, m2, m3, '(claimed 768, 7055544, 98341742893133)', flush=True)
# small p+q < 9 cases are covered by the exhaustive h<=10 enumeration; sanity-check directly too
m0 = min(f(mpow(B, p), mpow(B, q)) for p in range(1, 9) for q in range(p, 9) if p + q < 9)
print('f small (p+q<9) min', m0, flush=True)

#!/usr/bin/env python3
"""Opus audit: independent exact verification of all 2^16 labelings.

For each labeling L (bit i set = point i POSITIVE), pick a certificate row whose
fixed +/- agree with L. For each of the four triples (a,b,c) build the plane
n.x = 1 with n.p_a = 1 + eps*e_a etc. (e=+1 for negative, -1 for positive),
solved with Fractions. Intersect each three planes to get 4 vertices (Fractions).
Then compute barycentric coordinates of all 16 points w.r.t. those 4 vertices
(Fractions) and check: det != 0, positives have all four coords > 0,
negatives have some coord < 0. Also check origin interior.
Independent of check.py/direct.py (written from the problem statement only).
"""
import sys
from fractions import Fraction as F
from multiprocessing import Pool

def solve3(M, rhs):
    # Gaussian elimination over Fractions
    A = [[F(x) for x in row] + [F(r)] for row, r in zip(M, rhs)]
    n = 3
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            raise ValueError("singular")
        A[c], A[piv] = A[piv], A[c]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c] / A[c][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][3] / A[i][i] for i in range(n)]

def det4(M):
    M = [list(r) for r in M]
    d = F(1)
    for c in range(4):
        piv = next((r for r in range(c, 4) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, 4):
            f = M[r][c] / M[c][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return d

def load(path):
    lines = open(path).read().split("\n")
    lines = [l for l in lines if l.strip()]
    P = [tuple(int(v) for v in l.split()) for l in lines[:16]]
    rows = []
    for l in lines[16:]:
        w, *tr = l.split()
        rows.append((w, [[int(c, 16) for c in t] for t in tr]))
    return P, rows

P, ROWS = load(sys.argv[1] if len(sys.argv) > 1 else "../certificate.txt")
EPS = F(1, int(sys.argv[2])) if len(sys.argv) > 2 else F(1, 1000)
assert len(P) == 16 and len(set(P)) == 16 and len(ROWS) == 16

def rows_for(L):
    out = []
    for k, (w, tr) in enumerate(ROWS):
        ok = True
        for i, ch in enumerate(w):
            pos = (L >> i) & 1
            if ch == '+' and not pos: ok = False; break
            if ch == '-' and pos: ok = False; break
        if ok:
            out.append(k)
    return out

def check_label(L):
    rs = rows_for(L)
    if len(rs) != 1:
        return (L, f"matching rows {rs}")
    w, tr = ROWS[rs[0]]
    freeidx = sorted(i for t in tr for i in t)
    if freeidx != [i for i, c in enumerate(w) if c == '.']:
        return (L, "triples != dots")
    planes = []
    for t in tr:
        rhs = [1 + EPS * (-1 if (L >> i) & 1 else 1) for i in t]
        planes.append(solve3([P[i] for i in t], rhs))
    V = []
    for j in range(4):
        others = [planes[k] for k in range(4) if k != j]
        V.append(solve3(others, [1, 1, 1]))
    H = [v + [F(1)] for v in V]
    D = det4(H)
    if D == 0:
        return (L, "degenerate tetrahedron")
    def bary(p):
        lam = []
        for i in range(4):
            Hi = [row[:] for row in H]
            Hi[i] = [F(p[0]), F(p[1]), F(p[2]), F(1)]
            lam.append(det4(Hi) / D)
        assert sum(lam) == 1
        return lam
    if not all(l > 0 for l in bary((0, 0, 0))):
        return (L, "origin not interior")
    for i, p in enumerate(P):
        lam = bary(p)
        if (L >> i) & 1:
            if not all(l > 0 for l in lam):
                return (L, f"positive {i} not strictly interior {lam}")
        else:
            if not any(l < 0 for l in lam):
                return (L, f"negative {i} in closed tetrahedron {lam}")
    return None

if __name__ == "__main__":
    lo = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    hi = int(sys.argv[4]) if len(sys.argv) > 4 else 65536
    with Pool(4) as pool:
        bad = [r for r in pool.imap_unordered(check_label, range(lo, hi), chunksize=256) if r]
    print(f"eps={EPS} checked {hi-lo} labelings, failures={len(bad)}")
    for b in bad[:20]:
        print("FAIL", b)
    sys.exit(1 if bad else 0)

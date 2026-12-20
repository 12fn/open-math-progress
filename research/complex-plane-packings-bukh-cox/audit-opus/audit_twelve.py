"""Audit: independent high-precision polish of the twelve-plane witness.
Uses twelve.txt ONLY for its rounded centre X/S as a starting point.
Own equations: FULL 4x4 block Grams (2) (no reduction via (3)), Pluecker (1), s^2=3.
Then builds 12 actual 5x2 isometries g^h A_j, g=diag(1,1,w,w,w^2), and computes all
66 |det(A^* B)| directly from matrices."""
import mpmath as mp
from itertools import combinations
from pathlib import Path
mp.mp.dps = 80

rows = [list(map(int, l.split())) for l in Path('../twelve.txt').read_text().splitlines()]
S = mp.mpf(10)**24
x = [mp.mpf(r[0])/S for r in rows]          # 81 reals: s, then 4 x 10 complex
EDGES = list(combinations(range(5), 2))       # 12,13,...,45 (0-based)
BLK = {0: [(0, 1), (2, 4), (3, 4)], 1: [(0, 2), (0, 3), (1, 2), (1, 3)], 2: [(0, 4), (1, 4), (2, 3)]}

def unpack(x):
    s = x[0]
    Z = [[mp.mpc(x[1+20*j+2*k], x[2+20*j+2*k]) for k in range(10)] for j in range(4)]
    return s, Z

def target(a, j, k, s):
    t = (3-s)/2; c = (s-1)/2; d = 1 if j == k else 0
    if j == 0 or k == 0:
        if a == 0:
            return t if j == k else c
        return 1 if j == k else 0
    return d-mp.mpf(1)/3+(t/3, 2*t/3, 0)[a]

def resid(x):
    s, Z = unpack(x)
    out = [s*s-3]
    for a, edges in BLK.items():
        idx = [EDGES.index(e) for e in edges]
        for j in range(4):
            for k in range(j, 4):
                h = mp.fsum(mp.conj(Z[j][i])*Z[k][i] for i in idx)
                out.append(h.real-target(a, j, k, s))
                if j != k:
                    out.append(h.imag)
    for j in range(4):
        z = dict(zip(EDGES, Z[j]))
        for u, v in combinations(range(2, 5), 2):
            p = z[(0, 1)]*z[(u, v)]-z[(0, u)]*z[(1, v)]+z[(0, v)]*z[(1, u)]
            out += [p.real, p.imag]
    return out

def jac(x, h=mp.mpf(10)**-35):
    cols = []
    for i in range(len(x)):
        xp = list(x); xm = list(x); xp[i] += h; xm[i] -= h
        fp, fm = resid(xp), resid(xm)
        cols.append([(a-b)/(2*h) for a, b in zip(fp, fm)])
    return mp.matrix([[cols[i][r] for i in range(len(x))] for r in range(len(cols[0]))])

F = resid(x)
print("equations:", len(F), " start residual:", mp.nstr(max(abs(f) for f in F), 5))
for it in range(6):
    J = jac(x)
    U, Sv, V = mp.svd_r(J)
    rank = sum(1 for v in Sv if v > mp.mpf(10)**-20)
    Fv = mp.matrix(F)
    UtF = U.T*Fv
    dx = mp.matrix(len(x), 1)
    for i in range(rank):
        coef = UtF[i]/Sv[i]
        for r in range(len(x)):
            dx[r] += V[i, r]*coef
    x = [xi-dx[i] for i, xi in enumerate(x)]
    F = resid(x)
    res = max(abs(f) for f in F)
    print(f"iter {it}: rank {rank}, smallest kept sv {mp.nstr(Sv[rank-1],4)}, step {mp.nstr(mp.norm(dx),4)}, residual {mp.nstr(res,5)}")
    if res < mp.mpf(10)**-70:
        break
x0 = [mp.mpf(r[0])/S for r in rows]
print("distance of polished root from certificate centre (sup):", mp.nstr(max(abs(a-b) for a, b in zip(x, x0)), 5),
      " (contraction radius nM/S = 7.1e-13)")

s, Z = unpack(x)
print("s - sqrt3 =", mp.nstr(s-mp.sqrt(3), 5))
w = mp.exp(2j*mp.pi/3)
g = [1, 1, w, w, w**2]
mats = []
for j in range(4):
    z = dict(zip(EDGES, Z[j]))
    a = [1, 0]+[-z[(1, u)]/z[(0, 1)] for u in range(2, 5)]
    b = [0, z[(0, 1)]]+[z[(0, u)] for u in range(2, 5)]
    A = mp.matrix([[a[i], b[i]] for i in range(5)])
    wd = [A[p, 0]*A[q, 1]-A[q, 0]*A[p, 1] for p, q in EDGES]
    assert max(abs(wd[i]-Z[j][i]) for i in range(10)) < mp.mpf(10)**-60
    for hh in range(3):
        B = mp.matrix([[g[i]**hh*A[i, 0], g[i]**hh*A[i, 1]] for i in range(5)])
        Q, _ = mp.qr(B)
        Q = Q[:, 0:2]
        E = Q.H*Q-mp.eye(2)
        assert max(abs(E[p, q]) for p in range(2) for q in range(2)) < mp.mpf(10)**-70
        mats.append(Q)
tgt = 1/(2+3*mp.sqrt(3))
dets = [abs(mp.det(mats[i].H*mats[j])) for i, j in combinations(range(12), 2)]
print("twelve: 66 pairs; max|det|-target =", mp.nstr(max(dets)-tgt, 5), " min|det|-target =", mp.nstr(min(dets)-tgt, 5))
print("target 1/(2+3sqrt3) =", mp.nstr(tgt, 30), " FS angle =", mp.nstr(mp.acos(tgt), 15),
      " scaled =", mp.nstr(2*mp.acos(tgt)/mp.pi, 15))
# also the 12 planes really are distinct and Pluecker span dimension
import itertools

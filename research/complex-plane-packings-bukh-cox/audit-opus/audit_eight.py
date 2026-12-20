"""Audit: build the 8 planes in C^4 from proof.md's radicals, as 4x2 isometries,
and compute every |det(A_i^* A_j)| at 60 digits, plus an exact sympy check."""
import mpmath as mp
import sympy as sp
from itertools import combinations
mp.mp.dps = 60

def build(sqrt, I):
    s = sqrt(3); u = sqrt(2+2*s)
    a = sqrt(1+s); b = sqrt(s-1); p = sqrt(1+s+u); q = sqrt(1+s-u)
    rows = []
    for e in (1, -1):
        rows += [[a, e*p, 0, 0, e*q, b], [a, e*q, 0, 0, -e*p, -b],
                 [b, 0, e*p, -I*e*q, 0, I*a], [b, 0, e*q, I*e*p, 0, -I*a]]
    return rows, s

# coordinate order 12,13,14,23,24,34 (1-based indices)
def plane_from_pl(z, M):
    z12, z13, z14, z23, z24, z34 = z
    # a = (1,0,-z23/z12,-z24/z12), b=(0,z12,z13,z14)
    a = [1, 0, -z23/z12, -z24/z12]; bb = [0, z12, z13, z14]
    return M([[a[i], bb[i]] for i in range(4)])

def wedge(A):
    out = []
    for i, j in combinations(range(4), 2):
        out.append(A[i, 0]*A[j, 1]-A[j, 0]*A[i, 1])
    return out

# ---- high precision mpmath path: actual matrices
rows, s = build(mp.sqrt, mp.mpc(0, 1))
mats = []
for z in rows:
    z = [mp.mpc(x) for x in z]
    A = plane_from_pl(z, mp.matrix)
    w = wedge(A)
    assert max(abs(w[k]-z[k]) for k in range(6)) < mp.mpf(10)**-50, "wedge mismatch"
    # Gram-Schmidt orthonormalize
    c0 = A[:, 0]; c0 = c0/mp.norm(c0)
    c1 = A[:, 1]-c0*(c0.H*A[:, 1])[0]; c1 = c1/mp.norm(c1)
    Q = mp.matrix(4, 2)
    for i in range(4):
        Q[i, 0] = c0[i]; Q[i, 1] = c1[i]
    E = Q.H*Q - mp.eye(2)
    assert max(abs(E[i, j]) for i in range(2) for j in range(2)) < mp.mpf(10)**-55
    mats.append(Q)
target = 1/(1+2*s)
dets = [abs(mp.det(mats[i].H*mats[j])) for i, j in combinations(range(8), 2)]
print("eight: 28 pairs; max |det| - target =", mp.nstr(max(dets)-target, 5),
      " min - target =", mp.nstr(min(dets)-target, 5))
print("target 1/(1+2sqrt3) =", mp.nstr(target, 30), " FS angle =", mp.nstr(mp.acos(target), 15),
      " scaled =", mp.nstr(2*mp.acos(target)/mp.pi, 15))

# ---- exact sympy path: Pluecker inner products, which equal det(A^*B) for orthonormal bases
rows, s = build(sp.sqrt, sp.I)
def ip(x, y): return sum(sp.conjugate(xi)*yi for xi, yi in zip(x, y))
ok = True
for z in rows:
    pl = sp.simplify(z[0]*z[5]-z[1]*z[4]+z[2]*z[3])
    ok &= (sp.nsimplify(sp.N(pl, 80), [sp.sqrt(3)]) == 0) and abs(sp.N(pl, 80)) < 1e-70
nrm = [sp.radsimp(sp.expand(ip(z, z))) for z in rows]
mods = set()
for i, j in combinations(range(8), 2):
    v = sp.expand(ip(rows[i], rows[j])*sp.conjugate(ip(rows[i], rows[j])))
    mods.add(sp.nsimplify(sp.N(v, 80)))
print("exact: Pluecker relations vanish:", ok, "; norms^2:", set(map(lambda x: sp.nsimplify(sp.N(x, 80), [sp.sqrt(3)]), nrm)),
      "; |<zi,zj>|^2 values:", mods)

#!/usr/bin/env python3
"""Independent referee checker (audit-opus). Shares no code with check.py.

Geometry: triangular lattice as Eisenstein integers z = x + y*w, w = e^{i pi/3},
stored as integer pairs (x, y).  w^2 = w - 1.  Multiplication by w rotates 60 deg.
Faces at the origin are {0, d_i, d_{i+1}}.  A move (u, v) = go to hub u through
face {0,u,v}.  The child frame is the unique lattice isometry T with
T(0)=u, T(-1)=0, T(-1+w)=v, derived here by solving for T(1), T(w) as images
of a basis, then checking T is a lattice isometry (preserves the 6 unit vectors).
"""
import sys
from fractions import Fraction

def mul_w(z):  # (x + y w) * w = x w + y w^2 = x w + y (w - 1) = -y + (x+y) w
    x, y = z
    return (-y, x + y)

D = [(1, 0)]
for _ in range(5):
    D.append(mul_w(D[-1]))
assert D == [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
add = lambda a, b: (a[0] + b[0], a[1] + b[1])
sub = lambda a, b: (a[0] - b[0], a[1] - b[1])
scal = lambda k, a: (k * a[0], k * a[1])
O = (0, 0)
B = D[3]                 # predecessor hub
C = D[2]                 # unused corner of the incoming face
INCOMING = frozenset([O, B, C])

def slots():
    # Proof.md section 4 spec: ring r, i = 0..5, s = 0..r-1, offset (r-s) d_i + s d_{i+1}
    pts = []
    for r in range(1, 7):
        for i in range(6):
            for s in range(r):
                pts.append(add(scal(r - s, D[i]), scal(s, D[(i + 1) % 6])))
    assert len(pts) == len(set(pts)) == 126 and O not in pts
    return pts

def moves():
    faces = [frozenset([O, D[i], D[(i + 1) % 6]]) for i in range(6)]
    out = []
    for f in faces:
        if f == INCOMING:
            continue                      # cannot reuse the incoming dice face
        for u in f - {O}:
            if u == B:
                continue                  # cannot revisit predecessor hub
            (v,) = f - {O, u}
            out.append((u, v))
    spec = [(0, 1), (0, 5), (1, 2), (1, 0), (2, 1), (4, 5), (4, 3), (5, 0), (5, 4)]
    spec_moves = [(D[a], D[b]) for a, b in spec]
    assert sorted(out) == sorted(spec_moves) and len(out) == 9
    return spec_moves

def frame(u, v):
    # T(z) = u + L(z), L linear on basis 1, w.  T(-1)=0 => L(1)=u.
    # T(-1+w)=v => L(w) = v - u + L(1) = v.
    L1, Lw = u, v
    T = lambda z: add(u, add(scal(z[0], L1), scal(z[1], Lw)))
    assert T(O) == u and T(B) == O and T(C) == v
    # isometry check: unit vectors go to unit vectors
    for d in D:
        assert sub(T(d), T(O)) in D
    return T

def main(path, a):
    pts = slots()
    mv = moves()
    Ts = [frame(u, v) for u, v in mv]
    rows = []
    with open(path) as f:
        for line in f:
            p = line.split()
            assert len(p) == 11
            m = int(p[0], 16)
            assert 0 < m < (1 << 126)
            S = frozenset(pts[k] for k in range(126) if (m >> k) & 1)
            w = int(p[1]); assert w > 0
            ch = [int(t) for t in p[2:]]
            rows.append((S, w, ch))
    n = len(rows)
    assert rows[0][0] == frozenset([B]), "start row must remember only predecessor"
    P, Q = a * a - 1, 10 ** 12
    worst = Fraction(0)
    for i, (S, w, ch) in enumerate(rows):
        K = S | {O}
        tot = 0
        for (u, v), T, k in zip(mv, Ts, ch):
            if u in S:
                assert k == 0, (i, "blocked move needs 0")  # not needed for soundness
                continue
            assert 1 <= k <= n, (i, "missing child")
            Sk = rows[k - 1][0]
            for z in Sk:
                assert T(z) in K, (i + 1, k, "child invents obstacle")
            tot += rows[k - 1][1]
        assert Q * tot <= P * w, (i + 1, "weight")
        r = Fraction(tot, w)
        if r > worst:
            worst = r
    print(f"PASS {path}: {n} rows, max_i (Mw)_i/w_i = {float(worst):.12f}, "
          f"sqrt = {float(worst)**0.5:.9f}, bound sqrt(({a}^2-1)/1e12) = {((a*a-1)/1e12)**0.5:.9f}")
    return rows, mv

if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))

"""Independent referee computation of the mixed volume of system (11).

Supports are built directly from the monomials of (11) as read off the
physics (difference coordinates a_i=x-x_i, b_i=y-y_i, w_i=1/r_i, pivot i=0):
  force-x : 1, a_0, a_j w_j^3 (all j)
  force-y : 1, b_0, b_j w_j^3 (all j)
  diff-a_i: 1, a_0, a_i      (i != 0)
  diff-b_i: 1, b_0, b_i      (i != 0)
  dist_i  : 1, a_i^2 w_i^2, b_i^2 w_i^2
Two methods:
  (1) mixed cells of a random generic lifting (brute force over edge tuples),
  (2) polarization formula with qhull volumes of Minkowski sums (small n).
"""
import itertools, sys
import numpy as np
from scipy.spatial import ConvexHull


def supports(n):
    d = 3 * n
    A = lambda i: i
    B = lambda i: n + i
    W = lambda i: 2 * n + i
    def mono(**kw):
        v = np.zeros(d, dtype=int)
        for k, e in kw.items():
            v[int(k[1:])] += e
        return v
    def m(pairs):
        v = np.zeros(d, dtype=int)
        for idx, e in pairs:
            v[idx] += e
        return v
    rows = []
    z = np.zeros(d, dtype=int)
    rows.append([z, m([(A(0), 1)])] + [m([(A(j), 1), (W(j), 3)]) for j in range(n)])
    rows.append([z, m([(B(0), 1)])] + [m([(B(j), 1), (W(j), 3)]) for j in range(n)])
    for i in range(1, n):
        rows.append([z, m([(A(0), 1)]), m([(A(i), 1)])])
        rows.append([z, m([(B(0), 1)]), m([(B(i), 1)])])
    for i in range(n):
        rows.append([z, m([(A(i), 2), (W(i), 2)]), m([(B(i), 2), (W(i), 2)])])
    return [np.array(r, dtype=float) for r in rows]


def mv_cells(n, seed=0, batch=200000):
    rng = np.random.default_rng(seed)
    rows = supports(n)
    d = 3 * n
    lifts = [rng.random(len(r)) for r in rows]
    pair_lists = [list(itertools.combinations(range(len(r)), 2)) for r in rows]
    total = 0.0
    ncell = 0
    allcombos = itertools.product(*[range(len(p)) for p in pair_lists])
    # precompute edge vectors per row/pair
    E = [np.array([rows[k][q] - rows[k][p] for p, q in pair_lists[k]]) for k in range(d)]
    R = [np.array([lifts[k][p] - lifts[k][q] for p, q in pair_lists[k]]) for k in range(d)]
    while True:
        chunk = list(itertools.islice(allcombos, batch))
        if not chunk:
            break
        C = np.array(chunk)
        M = np.stack([E[k][C[:, k]] for k in range(d)], axis=1)  # (N,d,d)
        rhs = np.stack([R[k][C[:, k]] for k in range(d)], axis=1)  # (N,d)
        det = np.linalg.det(M)
        ok = np.abs(det) > 1e-9
        if not ok.any():
            continue
        M, rhs, C, det = M[ok], rhs[ok], C[ok], det[ok]
        u = np.linalg.solve(M, rhs[..., None])[..., 0]  # (p-q).u... see below
        # condition: lift(p)+p.u == lift(q)+q.u  <=> (q-p).u = lift(p)-lift(q)
        good = np.ones(len(C), dtype=bool)
        for k in range(d):
            vals = lifts[k][None, :] + u @ rows[k].T  # (N, |row|)
            p = np.array([pair_lists[k][c][0] for c in C[:, k]])
            mn = vals[np.arange(len(C)), p]
            others = vals - mn[:, None]
            mask = np.ones_like(others, dtype=bool)
            mask[np.arange(len(C)), p] = False
            q = np.array([pair_lists[k][c][1] for c in C[:, k]])
            mask[np.arange(len(C)), q] = False
            others = np.where(mask, others, np.inf)
            good &= others.min(axis=1) > 1e-9
        total += np.abs(det[good]).sum()
        ncell += good.sum()
    return total, ncell


def vol(points):
    pts = np.unique(np.round(points, 9), axis=0)
    d = pts.shape[1]
    if len(pts) <= d:
        return 0.0
    if np.linalg.matrix_rank(pts - pts[0]) < d:
        return 0.0
    return ConvexHull(pts).volume


def mv_polar(n):
    rows = supports(n)
    d = 3 * n
    tot = 0.0
    for r in range(d + 1):
        for T in itertools.combinations(range(d), r):
            if not T:
                continue
            pts = np.zeros((1, d))
            for k in T:
                pts = (pts[:, None, :] + rows[k][None, :, :]).reshape(-1, d)
                pts = np.unique(pts, axis=0)
            tot += (-1) ** (d - r) * vol(pts)
    return tot


if __name__ == "__main__":
    which = sys.argv[1]
    for n in map(int, sys.argv[2:]):
        f = (9 * n * n + n + 2) * 2 ** (n - 1)
        if which == "cells":
            for s in (0, 1):
                v, c = mv_cells(n, seed=s)
                print(f"cells n={n} seed={s}: MV={v:.6f} cells={c} formula={f}", flush=True)
        else:
            print(f"polar n={n}: MV={mv_polar(n):.6f} formula={f}", flush=True)

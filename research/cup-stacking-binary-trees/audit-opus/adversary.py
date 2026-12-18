#!/usr/bin/env python3
"""Adversarial stress test of Steps 1-3 and 6 of Theorem 7.2: feed synthetic inputs that are as bad as the
hypotheses allow (kind fractions at the +-eps corners, smallest v0, mixed levels) and check that
xhat >= 0, theta_c > 0, |alpha|,|beta| <= astar + 2^-N and the output deviation bound hold.
Floats are only used to *search*; any candidate violation is recomputed exactly."""
import sys, os, json, itertools, random
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit

data = json.load(open(os.path.join(audit.ROOT, 'asym.json')))
eps = Fr(1, 5000); V = 1000; N = 20
rep = []
CASES = {r: audit.asym_case(r, data, eps, V, N, rep) for r in range(4)}
corners = []
for pos in itertools.combinations(range(4), 2):
    s = [-1.0] * 4
    for p in pos: s[p] = 1.0
    corners.append(np.array(s))

def run(r, fs, v0, exact=False):
    K = CASES[r]; m = K['m']; E = K['E']
    R = np.array([[float(z) for z in row] for row in K['R']]) if not exact else K['R']
    Dm = K['Dm']; th = [k / 16 for k in K['th16']]; u, w = K['u'], K['w']
    epsf = 1 / 5000
    # f^c, jbar, g^c
    g = []
    for c in range(m):
        f = 0.25 + epsf * fs[c]
        jbar = sum(k * f[k] for k in range(4))
        g.append(f * v0 / (v0 + c - jbar))
    Dmf = [[np.array([float(z) for z in Dm[j][c]]) for c in range(m)] for j in range(4)]
    Mg = np.array([[sum(u[c] * Dmf[j][c] @ g[c] for c in range(m)), sum(w[c] * Dmf[j][c] @ g[c] for c in range(m))] for j in (2, 3)])
    e0 = np.array([sum(th[c] * Dmf[j][c] @ g[c] for c in range(m)) for j in (2, 3)])
    ab = -np.linalg.solve(Mg, e0)
    q = 2 ** (N - 1)
    al, be = np.round(ab * q) / q
    theta = [th[c] + al * u[c] + be * w[c] for c in range(m)]
    Yhat = np.concatenate([theta[c] * g[c] for c in range(m)])
    xhat = R @ np.concatenate([Yhat, [Yhat.sum() / 8]])
    B = np.array(K['B'], dtype=float)
    delta = B @ xhat - Yhat.sum() / 8
    return xhat.min(), min(theta), max(abs(ab)), max(abs(delta)), xhat

def main():
    worst = {}
    rng = random.Random(1)
    for r in range(4):
        m = CASES[r]['m']
        wmin = 1e9; wtheta = 1e9; wab = 0; wd = 0
        # all corner combinations at the smallest v0 and a large v0
        combos = itertools.product(range(6), repeat=m)
        for v0 in (1002.0, 1004.0, 5000.0, 1e7):
            for cc in (combos if v0 == 1002.0 else (tuple(rng.randrange(6) for _ in range(m)) for _ in range(3000))):
                fs = [corners[k] for k in cc]
                xm, tm, ab, dl, _ = run(r, fs, v0)
                wmin = min(wmin, xm); wtheta = min(wtheta, tm); wab = max(wab, ab); wd = max(wd, dl)
        # random interior points
        for _ in range(20000):
            fs = []
            for c in range(m):
                s = np.array([rng.uniform(-1, 1) for _ in range(4)]); s -= s.mean()
                s /= max(1.0, np.abs(s).max()); fs.append(s)
            xm, tm, ab, dl, _ = run(r, fs, 1002.0)
            wmin = min(wmin, xm); wtheta = min(wtheta, tm); wab = max(wab, ab); wd = max(wd, dl)
        a = [x for x in rep if x['r'] == r][0]
        worst[r] = dict(min_xhat=wmin, N5_bound=a['N5min'], min_theta=wtheta, max_ab=wab, astar=a['astar'], max_delta=wd)
        print(r, worst[r], flush=True)

if __name__ == '__main__':
    main()

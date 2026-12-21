#!/usr/bin/env python3
"""Opus audit: exact (Fraction) bistability witnesses for every labelled survivor in ../cases.txt.
For each survivor: map its arrows onto the class representative in ../rates.txt
(species swap allowed; parallel arrow at same source -> rescaled rate), then verify
exactly: F(1,1)=0; Jacobian at (1,1) has tr<0, det>0; origin: L Hurwitz exactly, or
(singular class) Lyapunov V=x+3y (or 3x+y) has V' = -a*y - b*x^2 + c*xy + d*y^2 with
a,b>0, d<=0 (so V'<0 near 0 in the quadrant), which gives quadrant-relative AS.
Then a numerical ODE spot check of convergence to both equilibria.
"""
from fractions import Fraction as Fr
import numpy as np
from scipy.integrate import solve_ivp

CPX = {'0': (0, 0), 'X': (1, 0), 'Y': (0, 1), 'A': (2, 0), 'M': (1, 1), 'B': (0, 2)}
SW = str.maketrans('XYAB', 'YXBA')

def vec(e):
    s, t = CPX[e[0]], CPX[e[1]]
    return (t[0] - s[0], t[1] - s[1])

def arrows(code):
    return [code[i:i + 2] for i in range(0, 8, 2)]

reps = {}
for line in open('../rates.txt'):
    key, code, *r = line.split()
    reps[key] = (arrows(code), [Fr(int(x)) for x in r])

def map_rates(net, key):
    rep, rr = reps[key]
    for swap in (False, True):
        tnet = [e.translate(SW) for e in net] if swap else list(net)
        rates = []
        used = set()
        ok = True
        for e in tnet:
            v = vec(e)
            m = None
            for j, f in enumerate(rep):
                if j in used or f[0] != e[0]:
                    continue
                w = vec(f)
                if v[0] * w[1] - v[1] * w[0] == 0 and v[0] * w[0] + v[1] * w[1] > 0:
                    m = j; break
            if m is None:
                ok = False; break
            used.add(m)
            w = vec(rep[m])
            lam = Fr(w[0] + w[1], v[0] + v[1]) if (v[0] + v[1]) != 0 else Fr(w[0], v[0]) if v[0] else Fr(w[1], v[1])
            rates.append(rr[m] * lam)
        if ok and len(used) == 4:
            return swap, rates
    return None

def F(net, k, z):
    out = [0, 0]
    for e, kk in zip(net, k):
        s = CPX[e[0]]; v = vec(e)
        m = kk * z[0] ** s[0] * z[1] ** s[1]
        out[0] += m * v[0]; out[1] += m * v[1]
    return out

def J(net, k, z, linear_only=False):
    M = [[Fr(0)] * 2 for _ in range(2)]
    for e, kk in zip(net, k):
        s = CPX[e[0]]; v = vec(e)
        if linear_only and sum(s) != 1:
            continue
        for c in range(2):
            if s[c] == 0:
                continue
            d = kk * s[c] * Fr(z[0]) ** (s[0] - (c == 0)) * Fr(z[1]) ** (s[1] - (c == 1))
            for r in range(2):
                M[r][c] += d * v[r]
    return M

def hurwitz(M):
    return M[0][0] + M[1][1] < 0 and M[0][0] * M[1][1] - M[0][1] * M[1][0] > 0

def vdot(net, k, wts):
    # coefficients of V' for V = wts . z, as dict monomial -> coeff
    P = {}
    for e, kk in zip(net, k):
        s = CPX[e[0]]; v = vec(e)
        P[s] = P.get(s, 0) + kk * (wts[0] * v[0] + wts[1] * v[1])
    return P

def sim(net, k, z0, T=2000.0):
    kk = [float(x) for x in k]
    def f(t, z):
        return F(net, kk, [max(z[0], 0.0), max(z[1], 0.0)])
    s = solve_ivp(f, (0, T), z0, method='LSODA', rtol=1e-10, atol=1e-14)
    return s.y[:, -1]

n = 0; fails = []
for line in open('../cases.txt'):
    code, r, tag, label = line.split()
    if label == '-':
        continue
    n += 1
    net = arrows(code)
    m = map_rates(net, label)
    if m is None:
        fails.append((code, 'no mapping')); continue
    swap, k = m
    one = (Fr(1), Fr(1))
    if F(net, k, one) != [0, 0]:
        fails.append((code, 'F(1,1)!=0')); continue
    if not hurwitz(J(net, k, one)):
        fails.append((code, 'interior not Hurwitz')); continue
    if any(e[0] == '0' for e in net):
        fails.append((code, 'origin not equilibrium')); continue
    L = J(net, k, (0, 0), linear_only=True)
    how = 'L-Hurwitz'
    if not hurwitz(L):
        wts = (3, 1) if swap else (1, 3)
        P = vdot(net, k, wts)
        lin_fast = (0, 1) if not swap else (1, 0)   # species with linear decay of V
        lin_zero = (1, 0) if not swap else (0, 1)
        sq_slow = (2, 0) if not swap else (0, 2)
        sq_fast = (0, 2) if not swap else (2, 0)
        ok = (P.get((0, 0), 0) == 0 and P.get(lin_zero, 0) == 0 and P.get(lin_fast, 0) < 0
              and P.get(sq_slow, 0) < 0 and P.get(sq_fast, 0) <= 0
              and set(P) <= {(0, 1), (1, 0), (2, 0), (0, 2), (1, 1)})
        if not ok:
            fails.append((code, 'singular origin Lyapunov fails', P)); continue
        how = 'Lyapunov'
    # numerical spot check: start near origin and near (1,1)
    a = sim(net, k, [1e-3, 1e-3]); b = sim(net, k, [1.05, 0.95])
    numok = (np.linalg.norm(a) < 3e-4) and (np.linalg.norm(b - 1) < 1e-6)
    print(code, label, 'swap' if swap else 'id', [str(x) for x in k], how, 'sim-ok' if numok else f'SIM-WARN {a} {b}')
print('survivors', n, 'failures', len(fails))
for f in fails:
    print('FAIL', f)

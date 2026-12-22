"""Checks of the closed form Phi in EXTENSION.md, the fixed-ratio reversal, and super stability."""
import numpy as np
from math import gcd, pi, sin, cos, sqrt
from centre import critical, lam, build
def Phi(n, v, H, g):
    G = g/H; A = sin(pi*v/n)**2; c2 = 1-A; B = sin(pi*(n//2)/n)**2; r = c2/H**2
    L = A*G*G+2*G+1
    return ((r+2*G*G*(1+G)*c2)*((1+2*G)*r+2*(1+G)*L)
            - B*(1+2*G)/A*(r*r-2*G*(1+G)*c2*r+(1+G)**2*(G*G*c2-A*(1+G)**2))), L
rng = np.random.default_rng(1); worst = 0
P = [(n, v) for n in range(3, 41) for v in range(1, n//2+1) if gcd(n, v) == 1]
for n, v in P:
    for _ in range(50):
        H = float(np.exp(rng.uniform(-2, 3))); G = float(rng.choice([rng.uniform(-.49, 0), rng.uniform(0, 5)]))
        f, L = Phi(n, v, H, G*H); k = critical(n, v, H, G*H)
        worst = max(worst, abs(f/L**2-k)/(1+abs(k)))
        if 2*v == n-1: assert f > 0
print('closed form vs direct, worst relative error', worst)
for G in (1., -.4):
    print('(10,1), g/H =', G, [(H, round(lam(10, 1, H, G*H), 5), round(Phi(10, 1, H, G*H)[0], 3)) for H in (.3, .6, 1, 2, 2.3, 2.5, 3, 5, 20, 100)])
print('(10,1), g = 1 fixed', [(H, round(lam(10, 1, H, 1.), 5)) for H in (1, 2, 3, 5, 10, 20, 50)])
bad = 0
for n, v in P:
    if n > 16: continue
    for G in (-.45, -.2, 0, .3, 2., 10.):
        X, E, w = build(n, v, 1.2, 1.2*G); S = np.zeros((len(X),)*2)
        for i, j, t in E:
            S[i,i] += w[t]; S[j,j] += w[t]; S[i,j] -= w[t]; S[j,i] -= w[t]
        e = np.linalg.eigvalsh(S); ok = e[0] > -1e-9 and sum(abs(e) < 1e-9) == 4
        bad += ok != (2*v == n-1)
print('super stability classification mismatches:', bad)
fails = [(n, v) for n, v in P if n <= 14 and min(
    4*sin(pi*v/n)**2*cos(pi*v/n)**2*G*G*(sin(pi*v/n)**2*G*G+2*G+1)
    - sin(pi*(n//2)/n)**2*(1+2*G)*(G*G*cos(pi*v/n)**2-sin(pi*v/n)**2*(1+G)**2)
    for G in np.r_[np.linspace(-.4999, 5, 20000), np.geomspace(5, 1e4, 2000)]) < 0]
print('pairs n<=14 with a bad fixed ratio at all large H:', fails)

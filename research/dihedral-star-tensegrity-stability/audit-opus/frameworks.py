"""Referee's own test.  Uses only the source paper's eqs (1),(2),(12) and its labels.
No force densities, twist or formula from the author folder enter the matrices:
the self-stress is the numerical null space of the equilibrium matrix."""
import sys
import numpy as np
from math import gcd, pi, cos, sin, sqrt, ceil
from scipy.optimize import brentq
from scipy.linalg import null_space, eigvalsh, svd, orth

def build(n, v, H, hand=1):
    Cv, Sv, S2 = cos(2*v*pi/n), sin(2*v*pi/n), sin(v*pi/n)
    r = np.array([Cv-1+sqrt(2-2*Cv), Sv]); r /= np.linalg.norm(r)      # (12)
    x0 = np.array([r[0], r[1], H/2]); xs = np.array([r[0], -r[1], -H/2])  # (2)
    P = []
    for base in (x0, xs):
        for i in range(n):
            a = 2*pi*i/n
            P.append([cos(a)*base[0]-sin(a)*base[1], sin(a)*base[0]+cos(a)*base[1], base[2]])
    P += [[0, 0, H/2], [0, 0, -H/2]]
    P = np.array(P)
    xv = np.array([Cv*x0[0]+Sv*x0[1], Sv*x0[0]-Cv*x0[1], -H/2])
    assert np.allclose(P[n+v], xv)                                     # label check
    E = [(i, n+i, 's') for i in range(n)] + [(i, n+(i+v) % n, 'v') for i in range(n)]
    E += [(i, 2*n, 'r') for i in range(n)] + [(n+i, 2*n+1, 'r') for i in range(n)]
    return P, E

def analyse(P, E):
    N = len(P); R = np.zeros((len(E), 3*N))
    for k, (i, j, _) in enumerate(E):
        d = P[i]-P[j]; R[k, 3*i:3*i+3] = d; R[k, 3*j:3*j+3] = -d
    sv = svd(R, compute_uv=False)
    W = null_space(R.T, rcond=1e-10)
    F = null_space(R, rcond=1e-10)
    T = np.zeros((3*N, 6))
    for i, (x, y, z) in enumerate(P):
        T[3*i:3*i+3] = [[1,0,0,0,z,-y],[0,1,0,-z,0,x],[0,0,1,y,-x,0]]
    Tq = orth(T)
    M = F @ null_space(Tq.T @ F, rcond=1e-9)
    q = W[:, 0]
    q = q/np.mean([q[k] for k, e in enumerate(E) if e[2] == 'v'])
    S = np.zeros((N, N))
    for w, (i, j, _) in zip(q, E):
        S[i,i] += w; S[j,j] += w; S[i,j] -= w; S[j,i] -= w
    return W.shape[1], q, M, S

def lam(n, v, H, info=False):
    P, E = build(n, v, H)
    k, q, M, S = analyse(P, E)
    l = eigvalsh(M.T @ np.kron(S, np.eye(3)) @ M)
    return (l[0], k, q, M, E) if info else l[0]

def formula(n, v):
    A = sin(pi*v/n)**2; B = sin(pi*(n//2)/n)**2
    return 0.0 if v == n//2 else cos(pi*v/n)*sqrt((sqrt(1+B*(B/A-1))-1)/B)

TABLE = {(4,1):.46,(5,1):.65,(6,1):.87,(7,1):1.02,(8,1):1.18,(9,1):1.30,(10,1):1.43,
         (7,2):.32,(9,2):.57,(8,3):.11,(10,3):.29}

if __name__ == '__main__':
    # arguments: largest n, then optionally smallest n
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    low = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    worst = 0; count = 0; zero = 0
    for n in range(low, top+1):
        for v in range(1, n//2+1):
            if gcd(n, v) != 1: continue
            count += 1
            l, k, q, M, E = lam(n, v, 1.3, True)
            s = sin(pi*v/n)
            want = {'s': -1, 'v': 1, 'r': 2*s}
            assert k == 1 and M.shape[1] == 2*n+1
            assert max(abs(a-want[e[2]]) for a, e in zip(q, E)) < 1e-8
            assert lam(n, v, 1.0001*cos(pi*v/n)/sqrt(s)) > 0
            f = formula(n, v)
            if f == 0:
                zero += 1
                assert min(lam(n, v, H) for H in (.03, .1, .3, 1, 3, 10)) > 0
                continue
            grid = np.r_[np.linspace(.15, .97, 6)*f, np.linspace(1.03, 6, 8)*f]
            sg = [lam(n, v, H) > 0 for H in grid]
            assert sg == [False]*6+[True]*8, (n, v, sg)
            lo, hi = .5*f, 2*f
            assert lam(n, v, lo) < 0 < lam(n, v, hi)
            for _ in range(24 if n <= 20 else 14):
                m = (lo+hi)/2
                if lam(n, v, m) > 0: hi = m
                else: lo = m
            lo = brentq(lambda H: lam(n, v, H), lo, hi, xtol=1e-12)     # polish inside bracket
            worst = max(worst, abs(lo-f))
            if (n, v) in TABLE:
                print((n, v), 'bisection %.6f formula %.6f table %.2f ceil .01: %s' %
                      (lo, f, TABLE[n, v], abs(ceil(100*f)/100-TABLE[n, v]) < 1e-9))
    print(f'{count} pairs for {low} <= n <= {top}, {zero} with h*=0, worst |bisection-formula| = {worst:.2e}')

"""Floating-point check of the critical-point results in proof.md (sections 6 to 8). Evidence, not proof.

Method: implicit Radau integration in the logarithms of both populations. It shares no code with
edge_enclosure.cpp or with the programs in audit-opus/ and audit-opus-2/.
  A. The example with weights (1,1): value at (1.05,1.41), minimizer, gradient, least value on the boundary.
  B. The construction of Theorem A+ for N=2,3,4 windows, with every coefficient positive.
  C. Propositions B, C and D on random or chosen coefficients.
Needs numpy and scipy.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize, minimize_scalar


def final(D, c, T, l, K=1.0):
    """Final populations. c = (r, gamma, alpha, beta, start). Window i is [i, i+l]."""
    r, g, al, be, start = c
    y = np.log(np.array(start, float))

    def flow(t, y, D):                    # one window or gap, t = elapsed time in it
        n = np.exp(y)
        room = 1-(n[0]+n[1])/K
        a = D/l
        return [r[i]*room-g[i]+g[1-i]*n[1-i]/n[i]-al[i]*a-2*be[i]*a*a*t for i in (0, 1)]

    N = len(D)
    for i in range(N):
        for length, dose in ((l, D[i]), (1-l if i < N-1 else T-(N-1)-l, 0.0)):
            if length > 0:
                s = solve_ivp(flow, (0, length), y, method='Radau', args=(dose,), rtol=1e-10, atol=1e-11)
                y = s.y[:, -1]
    return np.exp(y)


def value(D, c, p, T, l):
    return float(np.dot(p, final(D, c, T, l)))


def gradient(D, f, h=1e-3):
    out = []
    for i in range(len(D)):
        z = np.zeros(len(D))
        z[i] = h
        out.append((8*(f(D+z)-f(D-z))-f(D+2*z)+f(D-2*z))/(12*h))
    return np.array(out)


def need(test, why):
    if not test:
        sys.exit('FAILED: '+why)


def example():
    c = ((.04, .34), (.0001, .01), (.003, .5), (.3, .0005), (100/101, 1/101))
    f = lambda D: value(D, c, (1, 1), 31.0, .02)
    v = f(np.array([1.05, 1.41]))
    print(f'A. value at (1.05, 1.41): {v:.8f}')
    need(abs(v-.82287755) < 2e-8, 'value')
    best = minimize(f, [1.05, 1.41], method='Nelder-Mead', options=dict(xatol=1e-7, fatol=1e-13))
    D = best.x
    G = gradient(D, f)
    print(f'   minimizer ({D[0]:.5f}, {D[1]:.5f}), value {best.fun:.8f}, largest derivative {abs(G).max():.1e}')
    need(abs(D-np.array([1.03436, 1.43355])).max() < 2e-4 and abs(G).max() < 1e-6, 'minimizer')
    n1 = gradient(D, lambda D: final(D, c, 31.0, .02)[0])
    n2 = gradient(D, lambda D: final(D, c, 31.0, .02)[1])
    print('   derivatives of n1(T):', np.round(n1, 3), ' of n2(T):', np.round(n2, 3))
    need((n1 < 0).all() and (n2 > 0).all(), 'signs')
    low = 9
    for name, edge in (('D1=0', lambda u: (0, u)), ('D2=0', lambda u: (u, 0)), ('D1+D2=3', lambda u: (u, 3-u))):
        grid = np.linspace(0, 3, 61)
        vals = [f(np.array(edge(u))) for u in grid]
        k = int(np.argmin(vals))
        m = minimize_scalar(lambda u: f(np.array(edge(u))), method='bounded',
                            bounds=(grid[max(k-1, 0)], grid[min(k+1, 60)]))
        w = min(m.fun, min(vals))
        print(f'   least value on the edge {name}: {w:.5f}')
        low = min(low, w)
    need(abs(low-.84151) < 2e-5, 'boundary')


def construction():
    """Coefficients from the proof of Theorem A+, with the zeros replaced by small positive numbers."""
    rng = np.random.default_rng(11)
    l, eps = .1, 1e-6
    for N, m, p in ((2, 1, (1, 1)), (3, 1, (1, 1)), (3, 2, (.3, 1)), (4, 2, (1, 1))):
        te = N-1+l
        T, mu, cap = te+4, .5, 1.0
        M0 = 1-mu
        r2 = 5/(M0*(T-te))
        n2 = M0/(1+np.exp(r2*M0*te))      # reaches M0/2 at te without treatment
        c = ((eps, r2), (eps, eps), (eps, .3), (.5, eps), (mu, n2))
        f = lambda D: value(D, c, p, T, l)
        # sampled boundary: one amount 0, one amount at the cap, or the total used up
        edge = 9
        for _ in range(150):
            D = rng.random(N)*cap*rng.random()
            kind = rng.integers(3)
            if kind < 2:
                D[rng.integers(N)] = (0, cap)[kind]
            else:
                D *= m*cap/D.sum()
            if D.max() <= cap and D.sum() <= m*cap+1e-12:
                edge = min(edge, f(D))
        best = minimize(f, np.full(N, .05), method='Nelder-Mead',
                        options=dict(xatol=1e-7, fatol=1e-14, maxiter=3000))
        D = best.x
        # one amount moved to 0 from the minimizer is the closest competitor on the boundary
        for i in range(N):
            z = D.copy()
            z[i] = 0
            edge = min(edge, f(z))
        G = abs(gradient(D, f)).max()
        print(f'B. N={N}, m={m}, weights {p}: minimizer {np.round(D, 4)}, largest derivative {G:.1e}, '
              f'sampled boundary higher by {edge-best.fun:.1e}')
        need((D > .002).all() and (D < cap).all() and D.sum() < m*cap and G < 1e-6 and edge > best.fun+1e-7, 'construction')


def propositions():
    rng = np.random.default_rng(3)
    for k in range(60):                   # Proposition B, half the cases with one rate at the limit
        g = rng.uniform(.01, .5, 2)
        r = g.sum()*rng.uniform(.05, 1, 2)
        if k % 2:
            r[rng.integers(2)] = g.sum()
        start = np.array([g[1], g[0]])/g.sum()*(1 if k % 3 else rng.uniform(.2, 1))
        c = (r, g, np.exp(rng.uniform(-4, 0, 2)), np.exp(rng.uniform(-6, 0, 2)), start)
        D = rng.uniform(.1, 2, 2)
        T = rng.uniform(1.05, 6)
        for i in (0, 1):
            need(gradient(D, lambda D: np.log(final(D, c, T, .05)[i])).max() < 0, 'Proposition B')
    print('C. Proposition B: every derivative negative in 60 random cases')
    c = ((1e-4, 2e-4), (.2, .2), (.7, .02), (1e-5, 2e-5), (.3, .3))
    v = [value(np.array(D), c, (1, 1), 3, .02) for D in ((3, 0), (0, 3), (1.5, 1.5))]
    print('   Proposition C: (3,0), (0,3), (1.5,1.5) give', np.round(v, 5))
    need(v[2] < min(v[:2]), 'Proposition C')
    c = ((1e-4, 2e-4), (.2, .05), (.1, .1), (.03, .03), (.3, .5))
    grid = [(a, b) for a in np.linspace(0, 2, 9) for b in np.linspace(0, 2, 9) if a+b <= 2]
    at = min(grid, key=lambda D: value(np.array(D), c, (.3, 1), 3, .02))
    print('   Proposition D: grid minimum at', tuple(map(float, at)))
    need(sorted(at) == [0, 2], 'Proposition D')


if __name__ == '__main__':
    example()
    construction()
    propositions()
    print('critical_points.py: all as expected')

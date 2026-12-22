"""Independent floating-point check. Shares no code or method with generate.py or verify.py.

State: 3-stage Gauss-Legendre collocation (order 6, implicit), solved by fixed-point iteration.
Gradient: backward adjoint equation and quadrature, not the forward tangent system.
This is evidence, not proof.
"""
from math import sqrt

import itertools
import random

class P:                 # model constants
    def __init__(self, r, al, be, g, cap, start, w):
        self.r, self.al, self.be, self.g, self.cap, self.start, self.w = r, al, be, g, cap, start, w

HAND = P((.01, .02), (.5, 3.), (.001, .002), (.8, .8), 100., (1., 1.), .5)
def paper(w):            # the example inside the ranges of the source's experiments
    return P((.05, .05), (.9, .001), (.3, .001/3), (.29, .29), 1., (.5, .5), w)

s15 = sqrt(15)
C = (.5-s15/10, .5, .5+s15/10)
B = (5/18, 4/9, 5/18)
A = ((5/36, 2/9-s15/15, 5/36-s15/30),
     (5/36+s15/24, 2/9, 5/36-s15/24),
     (5/36+s15/30, 2/9+s15/15, 5/36))

def gauss(field, y, h):
    """One step; returns the new state and the stage states."""
    k = [field(q, y) for q in range(3)]
    for _ in range(100):
        ys = [[y[c]+h*sum(A[q][m]*k[m][c] for m in range(3)) for c in range(len(y))]
              for q in range(3)]
        new = [field(q, ys[q]) for q in range(3)]
        done = max(abs(u-v) for p, w in zip(new, k) for u, v in zip(p, w)) < 1e-16
        k = new
        if done:
            break
    return [y[c]+h*sum(B[m]*k[m][c] for m in range(3)) for c in range(len(y))], ys

def run(doses, p, steps=60, gapsteps=60, tail=0., weights=(1., 1.), gradient=True):
    """Return e and its derivatives in the amounts (not rates). Windows start at 0, 1, 2, ..."""
    grid = []
    for w, d in enumerate(doses):
        grid += [(d/p.w, w, j*p.w/steps, p.w/steps) for j in range(steps)]
        gap = 1-p.w if w < len(doses)-1 else tail
        if gap:
            grid += [(0., None, 0., gap/gapsteps)]*gapsteps
    n, stages = list(p.start), []
    for rate, w, t, h in grid:
        def field(q, v):
            s = t+C[q]*h
            room = 1-(v[0]+v[1])/p.cap
            kill = [p.al[i]*rate+2*p.be[i]*rate**2*s for i in (0, 1)]
            flow = p.g[0]*v[0]-p.g[1]*v[1]
            return [(p.r[0]*room-kill[0])*v[0]-flow, (p.r[1]*room-kill[1])*v[1]+flow]
        n, ys = gauss(field, n, h)
        stages.append(ys)
    value = weights[0]*n[0]+weights[1]*n[1]
    if not gradient:
        return value, None
    lam, grad = list(weights), [0.]*len(doses)
    for (rate, w, t, h), ys in zip(reversed(grid), reversed(stages)):
        def back(q, l):            # the step runs backwards, so stage q sits at 1-C[q]=C[2-q]
            m, s = ys[2-q], t+C[2-q]*h
            f = [p.al[i]*rate+2*p.be[i]*rate**2*s for i in (0, 1)]
            j11 = p.r[0]*(1-(2*m[0]+m[1])/p.cap)-f[0]-p.g[0]
            j12 = p.g[1]-p.r[0]*m[0]/p.cap
            j21 = p.g[0]-p.r[1]*m[1]/p.cap
            j22 = p.r[1]*(1-(m[0]+2*m[1])/p.cap)-f[1]-p.g[1]
            return [j11*l[0]+j21*l[1], j12*l[0]+j22*l[1]]
        lam, ls = gauss(back, lam, h)
        if w is not None:
            for q in range(3):
                m, s = ys[2-q], t+C[2-q]*h
                grad[w] -= h*B[q]/p.w*sum(ls[q][i]*m[i]*(p.al[i]+4*p.be[i]*rate*s) for i in (0, 1))
    return value, grad

def zero(f, lo, hi, tol):
    while hi-lo > tol:
        m = (lo+hi)/2
        lo, hi = (m, hi) if f(m) < 0 else (lo, m)
    return lo

if __name__ == '__main__':
    print('A. Example with a hand proof. Columns x, e(x,1-x), de/dx1, de/dx2, G\'(x)')
    for x in (0., .25, .4998720, .4998721, .5, .75, 1.):
        e, g = run((x, 1-x), HAND)
        print(f'{x:9.7f} {e:.12f} {g[0]:.12f} {g[1]:.12f} {g[0]-g[1]:+.3e}')
    def slope(x):
        g = run((x, 1-x), HAND)[1]
        return g[0]-g[1]
    print('zero of G\':', zero(slope, 0., 1., 1e-12))
    best = min((run((i/40, j/40), HAND, 6, 6, gradient=False)[0], i/40, j/40) for i in range(41) for j in range(41-i))
    print('minimum over a 1/40 grid of all feasible pairs, unused budget included:', best)
    G = [run((k/50, 1-k/50), HAND, 20, 20)[0] for k in range(51)]
    print('least second difference of G:', min((G[k-1]-2*G[k]+G[k+1])*2500 for k in range(1, 50)))

    print('B. Example in the source\'s setup, two windows, budget 3')
    for w in (.001, .01, .02):
        p = paper(w)
        print(f' window {w}:', *(f'({x},{3-x}) {run((x, 3-x), p, 60, 60, 1-w)[0]:.9f}' for x in (0., .75, 1.5, 2.25, 3.)))
        def slope(x):
            g = run((x, 3-x), p, 20, 10)[1]
            return g[0]-g[1]
        x = zero(slope, 0., 3., 1e-9)
        print(f'   stationary split {x:.7f}', *run((x, 3-x), p, 20, 10, 1-w))
    print('C. Thirty windows, budget 60')
    random.seed(7)
    for w in (.001, .02):
        p = paper(w)
        even = run([2.]*30, p, 6, 2, 1-w, gradient=False)[0]
        best, d = 9., None
        for trial in range(3):            # exchange descent over 0/3 schedules
            s = [3.]*20+[0.]*10
            random.shuffle(s)
            v = run(s, p, 6, 2, 1-w, gradient=False)[0]
            moved = True
            while moved:
                moved = False
                for i, j in itertools.product(range(30), repeat=2):
                    if s[i] > s[j]:
                        s[i], s[j] = s[j], s[i]
                        u = run(s, p, 6, 2, 1-w, gradient=False)[0]
                        if u < v*(1-1e-12):
                            v, moved = u, True
                        else:
                            s[i], s[j] = s[j], s[i]
            if v < best:
                best, d = v, ''.join(str(int(c)) for c in s)
        print(f' window {w}: even 2 per window {even:.8f}; best 0/3 schedule found {best:.8f} {d}', flush=True)
    print('D. Remark on Lemma 2.5: weights (0,1), r=.3, exchange .01, alpha=(1,.02), window .02, end at 2')
    p = P((.3, .3), (1., .02), (1/3, .02/3), (.01, .01), 1., (.5, .5), .02)
    for x in ((0., 0.), (.1, .1), (1., 0.), (0., 1.), (3., 0.), (0., 3.), (1.5, 1.5)):
        print('  ', x, *run(x, p, 20, 20, .98, (0., 1.)))

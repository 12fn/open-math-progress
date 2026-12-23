"""Second look at one-variable-form.md. Written for this page; shares no code with the programs in audit-opus/.
Floating point, not a proof.
1. The proposition against a direct minimization over w. For fixed x the function phi_w(x) - phi_w(D)^(x/D) is convex
   in w, so bisection on its derivative finds the smallest value. Near-threshold cases are included on purpose.
2. Unequal beta: the example where the condition holds at x=D/2 and fails elsewhere, and how often this happens.
3. Size of the last amount in the limit problem of Theorem 3: the root of v(1-(1-q)exp(-qv))=1 against the minimizer.
Needs numpy and scipy. Usage: python3 checks/one_variable.py"""
import math, random
import numpy as np
from scipy.optimize import brentq

def smallest(al, be, D, x):
    """smallest value over w of phi_w(x)/phi_w(D)^(x/D) - 1, and where"""
    S = lambda i, y: math.exp(-(al[i] + be[i]*y)*y)
    a, b, A, B, th = S(0, x), S(1, x), S(0, D), S(1, D), x/D
    slope = lambda w: (a - b) - th*(A - B)*(w*A + (1-w)*B)**(th-1)
    lo, hi = 0., 1.
    if slope(0.) >= 0: w = 0.
    elif slope(1.) <= 0: w = 1.
    else:
        for _ in range(200):
            w = (lo + hi)/2
            if slope(w) < 0: lo = w
            else: hi = w
    return (w*a + (1-w)*b)/(w*A + (1-w)*B)**th - 1, w

def proposition(al, be, D, x):
    """(does the proposition say that the condition fails at x, distance of its left side from 1, t0, lambda)"""
    S = lambda i, y: math.exp(-(al[i] + be[i]*y)*y)
    a, b, A, B, th = S(0, x), S(1, x), S(0, D), S(1, D), x/D
    if A == B: return False, 1., None, None
    mu = (a - b)/(A - B)
    la = a - mu*A if A < B else b - mu*B             # the same number; from the smaller end nothing cancels
    if mu <= 0: return False, 1., None, None
    t0 = (th/mu)**(1/(1-th))
    if not min(A, B) < t0 < max(A, B): return False, 1., None, None
    assert la > 0
    lhs = (la/(1-th))**(1-th)*(mu/th)**th
    return lhs < 1, abs(lhs - 1), t0, la

def part1(n=60000):
    R = random.Random(5); bad = fails = near = 0; worst = 0.
    for k in range(n):
        D = 10**R.uniform(-1, .7); th = R.uniform(.01, .99)
        al = [10**R.uniform(-2, .8) for _ in (0, 1)]; be = [10**R.uniform(-3, .3) for _ in (0, 1)]
        if k % 3 == 1:                               # equal beta near the threshold of Corollary 1
            be = [4/D**2*math.log(math.cosh(abs(al[0]-al[1])*D/4))*R.uniform(.9, 1.02)]*2
            th = R.uniform(.4, .6)
        if k % 3 == 2: be = [a/3 for a in al]        # equal ratios
        if max(al[i]*D + be[i]*D*D for i in (0, 1)) > 60: continue
        v, w = smallest(al, be, D, th*D); f, dist, t0, la = proposition(al, be, D, th*D)
        if dist < 1e-10: continue                    # too close to call in double precision
        fails += f; near += dist < 1e-2; bad += f != (v < -1e-15)
        if f:                                        # the smallest difference itself, lambda-(1-theta) t0^theta
            m = lambda i: math.exp(-(al[i] + be[i]*D)*D)
            tw = w*m(0) + (1-w)*m(1); worst = max(worst, abs(v*tw**th - (la - (1-th)*t0**th))/t0**th)
    print('1. proposition: disagreements', bad, '| condition fails in', fails, 'cases | within 1% of the border', near, '| largest relative error of the minimum %.1e' % worst)
    assert bad == 0 and fails > 1000 and near > 1000 and worst < 1e-9

def part2(n=1500):
    al, be, D = (3.980, .127), (.0220, 1.534), 1.460
    mid = smallest(al, be, D, D/2)[0]
    v, x, w = min((smallest(al, be, D, D*i/2000)[0], D*i/2000, smallest(al, be, D, D*i/2000)[1]) for i in range(1, 2000))
    print('2. example: smallest value at x=D/2 %.2e (holds), smallest over all x %.2e at x=%.4f=%.3f D, w=%.4f (fails)' % (mid, v, x, x/D, w))
    assert mid > 0 > v
    R = random.Random(11); fail = only = 0
    for _ in range(n):
        D = R.uniform(.3, 4); al = [10**R.uniform(-1, .7) for _ in (0, 1)]; be = [10**R.uniform(-2, .3) for _ in (0, 1)]
        vals = [smallest(al, be, D, D*i/60)[0] for i in range(1, 60)]
        if min(vals) < -1e-9:
            fail += 1; only += vals[29] > 1e-9
    print('   random unequal beta: condition fails in', fail, 'cases, in', only, 'of them not at x=D/2')
    assert only > 0

def part3():
    gx, gw = np.polynomial.legendre.leggauss(20)
    def slope(u, l, T, r2, q, g1):
        """G'(u) up to a positive factor, one window [0,l]. l_s(u) = -g1 (T-s) + c(s) u, all in closed form"""
        z = np.concatenate([[0], np.geomspace(1e-9, .5, 90)])
        s, wt = [], []
        for a, b in ((0., l), (l, T)):
            br = a + (b-a)*np.concatenate([z, 1 - z[-2::-1]])
            for p, r in zip(br[:-1], br[1:]): s.append((p+r)/2 + (r-p)/2*gx); wt.append((r-p)/2*gw)
        s = np.concatenate([[0.]] + s); wt = np.concatenate([[1/g1]] + wt)
        kE = -math.expm1(-r2*l)/(l*r2)
        c = np.where(s < l, (q/l)*((l-s) + (np.exp(-r2*l) - np.exp(-r2*s))/r2) - (l-s)/l + q*kE*(1 - math.exp(-r2*(T-l))),
                     q*kE*(np.exp(-r2*np.maximum(s-l, 0)) - math.exp(-r2*(T-l))))
        e = -g1*(T-s) + c*u
        return float(np.sum(wt*c*np.exp(e - e.max())))
    print('3. q, root of the balance equation, minimizer u/(l r2) at r2=1e3, 1e4, 1e5, and 1/q')
    for q in (.3, .5, .708, .9):
        root = brentq(lambda v: v*(1 - (1-q)*math.exp(-q*v)) - 1, .5, 20)
        for l, T, g1 in ((.2, .7, .5), (.05, 1.5, 2.)):
            out = [brentq(lambda v: slope(v*l*r2, l, T, r2, q, g1), .3, 8, xtol=1e-10) for r2 in (1e3, 1e4, 1e5)]
            print('   q=%.3f root %.4f' % (q, root), ['%.4f' % v for v in out], '1/q %.4f' % (1/q))
            assert abs(out[-1] - root) < 2e-3
part1(); part2(); part3(); print('one_variable.py: no disagreement')

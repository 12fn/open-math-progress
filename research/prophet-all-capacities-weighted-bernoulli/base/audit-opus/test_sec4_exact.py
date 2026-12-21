# audit2: exact-rational / high-precision redo of test_sec4 (float version suffered cancellation when q -> 0).
import math, random
from fractions import Fraction as Fr
import mpmath as mm
import numpy as np
from scipy.optimize import minimize
mm.mp.dps = 60
CS = '1.459352565957641558619765228405508214689'
def pb(ps, one):
    pm = [one]
    for p in ps:
        new = [0*one]*(len(pm)+1)
        for k, m in enumerate(pm): new[k] += m*(1-p); new[k+1] += m*p
        pm = new
    return pm + [0*one]*max(0, 4-len(pm))
def d3(pm): return sum(m*max(3-k, 0) for k, m in enumerate(pm))
def conv(a, b):
    out = [0*a[0]]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i+j] += x*y
    return out
def build(pj, px, py, one, C):
    pmJ = pb(pj, one); q = 1-pmJ[0]
    u = (1-pmJ[0]-pmJ[1])/q; w = (1-pmJ[0]-pmJ[1]-pmJ[2])/q
    pmX = pb(px, one); pmY = pb(py, one); r = pmY[0]
    z = (1-u)*pmX[0]; t = r*((u-w)*pmX[0]+(1-u)*pmX[1])
    V = 3-2*z-t
    P = 3+(1-q)*(1+u+w)-z*d3(conv(pmJ, pmX))-t*d3(conv(conv(pmJ, pmX), pmY))
    rhs = 0*one
    for i in range(len(pj)):
        lam = pj[i]/q
        for k in range(i): lam *= (1-pj[k])
        pmXi = conv(pb(pj[i+1:], one), pmX)
        rhs += lam*(4-3*C+pmXi[0]*(2*C-d3(pmXi))+r*pmXi[1]*(C-d3(conv(pmXi, pmY))))
    return V, P, rhs, (z, t, 1-z, 1-z-t, q)
# exact DP check of eq (5) and (6) on rational instances
def V_exact(inst):
    W = [Fr(0)]*4
    for off in reversed(inst):
        rest = 1-sum(p for _, p in off); new = [Fr(0)]*4
        for rr in range(1, 4):
            e = rest*W[rr]
            for x, p in off: e += p*max(W[rr], x+W[rr-1])
            new[rr] = e
        W = new
    return W[3]
def P_exact(inst):
    levels = sorted({x for off in inst for x, _ in off if x > 0}); tot = Fr(0); prev = Fr(0)
    for y in levels:
        pm = [Fr(1), Fr(0), Fr(0), Fr(0)]
        for off in inst:
            qq = sum(p for x, p in off if x >= y)
            if qq == 0: continue
            pm = [pm[0]*(1-qq), pm[1]*(1-qq)+pm[0]*qq, pm[2]*(1-qq)+pm[1]*qq, pm[3]+pm[2]*qq]
        tot += (y-prev)*(pm[1]+2*pm[2]+3*pm[3]); prev = y
    return tot
rng = random.Random(11); C = Fr(CS); bad5 = bad6 = 0; maxgap = None
for it in range(400):
    rp = lambda: Fr(rng.randint(1, 99), 100)**rng.choice([1, 2])
    pj = [rp() for _ in range(rng.randint(1, 3))]; px = [rp() for _ in range(rng.randint(0, 3))]; py = [rp() for _ in range(rng.randint(0, 3))]
    V, P, rhs, (z, t, A, B, q) = build(pj, px, py, Fr(1), C)
    inst = [[(B, Fr(1))]]*3 + [[(A, p)] for p in py] + [[(Fr(1), p)] for p in px] + [[(1/q, p)] for p in pj]
    if V_exact(inst) != V or P_exact(inst) != P: bad5 += 1
    g = (P-C*V)-rhs
    if g > 0: bad6 += 1
    maxgap = g if maxgap is None else max(maxgap, g)
print('exact: eq(5) mismatches', bad5, '/400 ; (6) violations', bad6, '; max (P-cV)-RHS6 =', float(maxgap))
# high-precision optimization of (P - c V)/V over few-trial vertex structures
Cm = mm.mpf(CS)
def obj(th, mj, mx, my):
    s = [1/(1+mm.exp(-mm.mpf(float(v)))) for v in np.clip(th, -40, 40)]
    V, P, rhs, _ = build(s[:mj], s[mj:mj+mx], s[mj+mx:], mm.mpf(1), Cm)
    return float(-(P-Cm*V)/V)
for mj in (1, 2, 3):
    for mx, my in ((1, 1), (3, 3), (6, 6)):
        best = 9
        for rep in range(3):
            th0 = np.random.default_rng(rep+10*mj+mx).normal(-1, 1.5, mj+mx+my)
            res = minimize(obj, th0, args=(mj, mx, my), method='Nelder-Mead', options={'maxiter': 3000, 'fatol': 1e-14})
            best = min(best, res.fun)
        print('mj=%d mx=%d my=%d  max (P-cV)/V = %.4e' % (mj, mx, my, -best), flush=True)

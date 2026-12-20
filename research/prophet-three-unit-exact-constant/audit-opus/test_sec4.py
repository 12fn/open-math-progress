# audit2: test proof.md eq (5) and the conditioning bound (6) on random 4-level vertex instances
# with NON-rare jackpot blocks (several trials, large probabilities), using a generic DP.
# Then maximize P - c*V and T_c-(3c-4) over few-trial structures.
import math, random
import numpy as np
from scipy.optimize import minimize
from attack2 import V_of, P_of
CSTAR = 1.459352565957641558619765228405508214689

def pb(ps):  # Poisson-binomial pmf, zero-padded to length >= 4
    pm = [1.0]
    for p in ps:
        new = [0.0]*(len(pm)+1)
        for k, m in enumerate(pm):
            new[k] += m*(1-p); new[k+1] += m*p
        pm = new
    return pm + [0.0]*max(0, 4-len(pm))
    return pm
def d3(pm): return sum(m*max(3-k, 0) for k, m in enumerate(pm))
def conv(a, b):
    out = [0.0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i+j] += x*y
    return out

def build(pj, px, py):
    pmJ = pb(pj); q = 1-pmJ[0]
    u = (1-pmJ[0]-pmJ[1])/q; w = (1-pmJ[0]-pmJ[1]-pmJ[2])/q
    pmX = pb(px); pmY = pb(py); r = pmY[0]
    z = (1-u)*pmX[0]; t = r*((u-w)*pmX[0]+(1-u)*pmX[1])
    A = 1-z; B = 1-z-t
    inst = [[(B, 1.0)]]*3 + [[(A, p)] for p in py] + [[(1.0, p)] for p in px] + [[(1/q, p)] for p in pj]
    V5 = 3-2*z-t
    P5 = 3+(1-q)*(1+u+w)-z*d3(conv(pmJ, pmX))-t*d3(conv(conv(pmJ, pmX), pmY))
    # RHS of (6)
    rhs = 0.0
    m = len(pj)
    for i in range(m):
        lam = math.prod(1-pj[k] for k in range(i))*pj[i]/q
        pmXi = conv(pb(pj[i+1:]), pmX)
        zi = pmXi[0]; ti = r*pmXi[1]
        rhs += lam*(4-3*CSTAR+zi*(2*CSTAR-d3(pmXi))+ti*(CSTAR-d3(conv(pmXi, pmY))))
    return inst, V5, P5, rhs

rng = random.Random(7)
worst_eq = 0; worst6 = -9; maxlhs = -9
for it in range(3000):
    pj = [rng.random()**rng.choice([1, 3]) for _ in range(rng.randint(1, 4))]
    px = [rng.random()**rng.choice([1, 3]) for _ in range(rng.randint(0, 4))]
    py = [rng.random()**rng.choice([1, 3]) for _ in range(rng.randint(0, 4))]
    inst, V5, P5, rhs = build(pj, px, py)
    V = V_of(inst); P = P_of(inst)
    worst_eq = max(worst_eq, abs(V-V5), abs(P-P5))
    lhs = P-CSTAR*V
    worst6 = max(worst6, lhs-rhs); maxlhs = max(maxlhs, lhs)
print('max |DP - eq(5)| over 3000 random vertex instances:', worst_eq)
print('max [(P-cV) - RHS(6)] (must be <=0):', worst6)
print('max (P - c*V) (must be <=0):', maxlhs)

# optimize P - c*V over vertex instances with 1..3 jackpot trials, up to 6+6 X/Y trials
def obj(th, mj, mx, my):
    s = 1/(1+np.exp(-th))
    inst, V5, P5, rhs = build(list(s[:mj]), list(s[mj:mj+mx]), list(s[mj+mx:]))
    return -(P5-CSTAR*V5)/V5
best = 9
for mj in (1, 2, 3):
    for mx, my in ((1, 1), (3, 3), (6, 6), (12, 12)):
        for rep in range(4):
            th0 = np.random.default_rng(rep+10*mj+mx).normal(-1, 1.5, mj+mx+my)
            res = minimize(obj, th0, args=(mj, mx, my), method='Nelder-Mead', options={'maxiter': 8000, 'fatol': 1e-13})
            best = min(best, res.fun)
        print('mj=%d mx=%d my=%d  best max (P-cV)/V = %.3e' % (mj, mx, my, -best))
print('Interpretation: max of (P - c*V)/V < 0 means V/P > rho on these structures.')

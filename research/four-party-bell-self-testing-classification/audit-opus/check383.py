# Exact Hessian of Z_383 / Z_24 / Z_318 at the maxima and local isolation scan for 383.
import sympy as sp, numpy as np
from scipy.optimize import minimize
from indep import beta, Pval, S

def Zsym(N):
    b = beta(N); th = sp.symbols('t0:5', real=True)
    Z = 0
    for s in range(16):
        bs = sp.Rational(int(round(b[s]*16)), 16)
        if bs == 0: continue
        Z += bs*sp.cos(th[0] + sum(((s >> i) & 1)*th[i+1] for i in range(4)))
    return Z, th

for N, pt in [(383, [sp.pi/2]*5), (383, [-sp.pi/2]*5), (318, [-sp.pi/2]*5), (24, None)]:
    Z, th = Zsym(N)
    if pt is None:
        # numerically located maximum for 24: theta = (pi/2,pi/2,-pi/2,0) local, fix global
        b = beta(N); loc = np.array([0.5, 0.5, -0.5, 0])*np.pi; t0 = -np.angle(Pval(b, loc))
        print('24 global phase / pi', t0/np.pi)
        pt = [sp.nsimplify(t0/np.pi)*sp.pi] + [sp.pi/2, sp.pi/2, -sp.pi/2, 0]
    sub = dict(zip(th, pt))
    val = sp.simplify(Z.subs(sub))
    g = [sp.simplify(sp.diff(Z, t).subs(sub)) for t in th]
    H = sp.Matrix(5, 5, lambda i, j: sp.simplify(sp.diff(Z, th[i], th[j]).subs(sub)))
    print(N, 'pt', pt, 'Z', val, 'grad', g, 'rank', H.rank(), 'charpoly', sp.factor(H.charpoly().as_expr()))
    print('   kernel', [list(v) for v in H.nullspace()])

# directional profile for 383
Z, th = Zsym(383); h = sp.symbols('h', real=True)
d = [0, 1, 1, 1, -1]
prof = sp.simplify(sp.expand_trig(Z.subs({th[i]: -sp.pi/2 + h*d[i] for i in range(5)})))
print('383 profile along d:', sp.simplify(prof), ' loss factor:', sp.factor(sp.simplify(2 - prof).rewrite(sp.cos)))
Z318, th3 = Zsym(318)
print('318 profile along d:', sp.simplify(Z318.subs({th3[i]: -sp.pi/2 + h*d[i] for i in range(5)})))

# local isolation: minimal loss of |P_383| on spheres of radius r around the 4-angle maximum
b = beta(383); c = -np.ones(4)*np.pi/2
rng = np.random.default_rng(3)
for r in [0.2, 0.1, 0.05, 0.02]:
    best = 1e9
    for _ in range(200):
        u0 = rng.normal(size=4)
        f = lambda u: 2 - abs(Pval(b, c + r*u/np.linalg.norm(u)))
        res = minimize(f, u0, method='Nelder-Mead', options={'xatol': 1e-12, 'fatol': 1e-16, 'maxiter': 4000})
        best = min(best, res.fun)
    print(f'r={r} min loss on sphere={best:.3e}  loss/r^4={best/r**4:.4f}')

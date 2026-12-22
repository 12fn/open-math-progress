#!/usr/bin/env python3
"""Numerical test of small-seeds.md and of open question 2 in CONJECTURES.md. Needs numpy and scipy (floating point, not a proof).

The state is X = v/|v_inf|, integrated through log X_i, so tiny seeds cause no
loss of accuracy.  Each run is compared with two logistic curves that start at
the same seed fraction c0: slope w (the 2020 formula) and slope
lam = largest eigenvalue of B-S (the repair)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

NETS = {
    'path3, cures 1,1.7,0.6':   ([(0,1,1.),(1,2,1.)], [1.,1.7,.6]),
    'pair, cures 1,2':          ([(0,1,1.)], [1.,2.]),
    'weighted4, cures differ':  ([(0,1,1.),(1,2,.5),(2,3,2.),(3,0,.7),(0,2,.3)], [.8,1.5,1.,2.2]),
    'path3, equal cures':       ([(0,1,1.),(1,2,1.)], [1.,1.,1.]),
}

class Net:
    def __init__(self, name, eps):
        edges, d = NETS[name]; n = len(d); d = np.array(d)
        B = np.zeros((n,n))
        for i,j,w in edges: B[i,j] = B[j,i] = w
        r = d**-.5; sym = r[:,None]*B*r
        B *= (1+eps)/np.linalg.eigvalsh(sym)[-1]
        sym = r[:,None]*B*r
        z = np.abs(np.linalg.eigh(sym)[1][:,-1]); x1 = r*z; x1 /= np.linalg.norm(x1)
        A = B-np.diag(d); ev, Y = np.linalg.eigh(A)
        self.n, self.d, self.B, self.eps = n, d, B, eps
        self.w = eps*(d@x1**2); self.lam = ev[-1]; self.y1 = np.abs(Y[:,-1])
        # steady state by Newton, from the leading-order amplitude
        v = x1*self.w/(x1**2@(B@x1))
        for _ in range(60):
            F = -d*v+(1-v)*(B@v); J = -np.diag(d)-np.diag(B@v)+(1-v)[:,None]*B
            v = v-np.linalg.solve(J, F)
        assert np.all((v>0)&(v<1)) and np.abs(-d*v+(1-v)*(B@v)).max() < 1e-15
        self.v = v; self.a = np.linalg.norm(v); self.om = v/self.a

    def run(self, X0, T):
        def rhs(t, l):
            X = np.exp(l); return -self.d+(1-self.a*X)*(self.B@X)/X
        def jac(t, l):
            X = np.exp(l); BX = self.B@X; R = self.B*X[None,:]*np.exp(-l)[:,None]
            return (1-self.a*X)[:,None]*R-np.diag((1-self.a*X)*BX/X+self.a*BX)
        s = solve_ivp(rhs, (0,T), np.log(X0), method='LSODA', jac=jac, rtol=1e-11, atol=1e-12,
                      dense_output=True, max_step=2/self.w)
        assert s.success
        return s.sol

def logistic(c0, mu, t):
    y = np.log(c0)-np.log1p(-c0)+mu*t
    return np.where(y>0, 1/(1+np.exp(-np.abs(y))), np.exp(-np.abs(y))/(1+np.exp(-np.abs(y))))

def sup_errors(N, X0):
    """sup over time of |X-q om| for q with slope w and with slope lam."""
    c0 = N.om@X0; T = (np.log(1/c0)+40)/N.w
    sol = N.run(X0, T)
    gap = np.linalg.eigvalsh(np.diag(N.d)-N.B)[1]
    t = np.unique(np.r_[0, np.geomspace(1e-3/gap, min(60/gap,T), 4000), np.linspace(0,T,60001)])
    X = np.exp(sol(t))
    return [np.linalg.norm(X-N.om[:,None]*logistic(c0,mu,t), axis=0).max() for mu in (N.w, N.lam)]

print("1. lam - w: positive when the cures differ, zero when they are equal")
for nm in NETS:
    print(f"   {nm:26s}", ' '.join(f"R0-1={e}: {Net(nm,e).lam-Net(nm,e).w:.3e}" for e in (.5,.1,.01)))

print("\n2. One fixed network, seeds c0*v_inf with c0 = e^-10, e^-50, e^-200, e^-600")
print("   sup of the relative error over all time")
for nm in NETS:
    for e in (.5,.1):
        N = Net(nm,e); r = [sup_errors(N, np.exp(-k)*N.om) for k in (10,50,200,600)]
        lam = [b for _,b in r]
        assert max(lam)-min(lam) < 2e-4               # repaired formula: no dependence on c0
        if 'equal' in nm: assert max(abs(a-b) for a,b in r) < 1e-8
        else: assert r[-1][0] > .6 and all(x[0] < y[0] for x,y in zip(r, r[1:]))
        print(f"   {nm:26s} R0={1+e}: slope w", ' '.join(f"{a:.4f}" for a,_ in r), "| slope lam", ' '.join(f"{b:.4f}" for _,b in r))

print("\n3. The explicit waiting time in the disproof: t1 = log(1/c0)/lam, then T")
print("   v(t1) >= s0*v_inf and v(t1+T) >= 0.99*v_inf are checked in the simulation")
for nm in list(NETS)[:3]:
    N = Net(nm,.5); m0 = (N.v/N.y1).min(); C = (N.B@N.y1).max()
    s0 = N.lam*m0/(N.lam+C*m0)*(N.y1/N.v).min(); m = (N.B@N.v).min()
    T = (np.log(.99/.01)-np.log(s0/(1-s0)))/m
    out = []
    for k in (50,200,600):
        t1 = k/N.lam; c0 = np.exp(-k); sol = N.run(c0*N.om, t1+T)
        lo1 = (np.exp(sol(t1))/N.om).min(); lo2 = (np.exp(sol(t1+T))/N.om).min(); q = float(logistic(c0,N.w,t1+T))
        assert lo1 >= s0 and lo2 >= .99
        out.append(f"c0=e^-{k}: formula {q:.4f}, NIMFA at least {lo2:.4f}")
    print(f"   {nm:26s} s0={s0:.3f} T={T:.1f};", '; '.join(out))

print("\n4. R0 -> 1.  (sup error - initial transverse part)/(R0-1), slope w and slope lam")
rng = np.random.default_rng(5)
for nm in NETS:
    for kind in ('parallel','one node','random'):
        for e in (1e-1,1e-2,1e-3):
            N = Net(nm,e); row = []
            u = N.om if kind=='parallel' else np.r_[1.,np.full(N.n-1,1e-12)] if kind=='one node' else rng.random(N.n)+.02
            for p in (0,1,2,6):
                size = .3 if p==0 else e**p
                X0 = size*u/(N.om@u); xi = np.linalg.norm(X0-(N.om@X0)*N.om)
                if (X0*N.a).max() >= 1: row.append(None); continue
                row.append([(z-xi)/e for z in sup_errors(N,X0)])
                assert row[-1][1] < .2                # repaired formula: bounded by a constant
            f = lambda k: ' '.join('   --  ' if r is None else f"{r[k]:7.3f}" for r in row)
            print(f"   {nm:26s} {kind:9s} R0-1={e:<6} c0=.3,e,e^2,e^6: w {f(0)} | lam {f(1)}")

print("\n5. Seeds c0 = exp(-L/(R0-1)), R0-1 = 0.01: sup error with slope w against tanh(log(1/c0)(lam-w)/(2(lam+w)))")
for nm in list(NETS)[:3]:
    N = Net(nm,.01); out = []
    for L in (.5,1,3,6):
        got = sup_errors(N,np.exp(-L/.01)*N.om)[0]; law = np.tanh(L/.01*(N.lam-N.w)/(2*(N.lam+N.w)))
        assert abs(got-law) < .001
        out.append(f"L={L}: {got:.4f}/{law:.4f}")
    print(f"   {nm:26s}", ' '.join(out))
print("\n6. Open question 2: integral I of the error for seeds c0*v_inf, minus (1/w-1/lam)*log(1/c0)")
print("   log(1/c0) = 5, 20, 100, 300, 680")
for nm in NETS:
    for e in (.1,.01,.001):
        N = Net(nm,e); out = []
        for k in (5,20,100,300,680):
            c0 = np.exp(-k); T = (k+45)/N.w; t = np.linspace(0,T,200001)
            E = np.linalg.norm(np.exp(N.run(c0*N.om,T)(t))-N.om[:,None]*logistic(c0,N.w,t), axis=0)
            I = (E[1:]+E[:-1]).sum()*(t[1]-t[0])/2
            out.append((I, I-(1/N.w-1/N.lam)*k))
        assert max(abs(b) for _,b in out) < .2 and abs(out[-1][1]-out[-2][1]) < .002
        print(f"   {nm:26s} R0-1={e:<6} I", ' '.join(f"{a:7.3f}" for a,_ in out), "| difference", ' '.join(f"{b:+.4f}" for _,b in out))
print("\nPASS small seeds: all numerical tests")

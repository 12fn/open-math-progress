#!/usr/bin/env python3
"""1. Equations (1),(20) integrated directly in v, as a check on nimfa_check.py.
2. Variants of the conjecture: time average, and square of the norm.
3. Theorem 3 of the 2020 paper with v(0)=c0*v_inf, c0 -> 0, unequal cures."""
import numpy as np
from scipy.integrate import solve_ivp
from nimfa_check import setup, integral, formula, net

def direct(B0, d, eps, frac):
    d = np.asarray(d, float); B, x1, w, v, a, om = setup(B0, d, eps)
    v0 = v*np.asarray(frac, float); U = np.arctanh(2*(v@v0)/(v@v)-1); n = len(d)
    def rhs(t, s):
        y = s[:n]; ap = .5*(1+np.tanh(w*t/2+U))*v
        return np.r_[-d*y+(1-y)*(B@y), np.linalg.norm(y-ap)/a]
    s = solve_ivp(rhs, (0, 45/w), np.r_[v0, 0], method='DOP853', rtol=1e-12, atol=1e-15)
    return s.y[-1, -1]

def supremum(B0, d, eps, logc0):
    """sup_t of the normalised error for v(0)=c0*v_inf; ODE for log X_i."""
    d = np.asarray(d, float); B, x1, w, v, a, om = setup(B0, d, eps); n = len(d)
    # l_i = log X_i - log om_i - log q(t) with q logistic: small deviations
    def q(t):
        y = logc0-np.log1p(-np.exp(logc0))+w*t
        return (1/(1+np.exp(-y)), 1/(1+np.exp(y))) if abs(y) < 700 else ((1., 0.) if y > 0 else (np.exp(y), 1.))
    def rhs(t, l):
        Q, Q1 = q(t); X = om*np.exp(l)           # X/q
        return -d+(1-a*Q*X)*(B@X)/X-w*Q1
    T = (-logc0+40)/w; T0 = max(0, -logc0-40)/w
    s = solve_ivp(rhs, (0, T), np.zeros(n), method='LSODA', rtol=1e-11, atol=1e-13,
                  max_step=1/w, t_eval=np.linspace(T0, T, 20001))
    assert s.success
    Q = np.array([q(t)[0] for t in s.t])
    E = np.linalg.norm(om[:,None]*np.expm1(s.y), axis=0)*Q
    return E.max(), s.t[E.argmax()]*w

if __name__ == '__main__':
    print("1. direct integration in v versus deviation variables, eps=0.05, 0.01")
    for nm, d, fr in (('K2',[1,1],[1,0]), ('P3',[1,1,1],[.3]*3), ('star6',[1,.5,2,1,1.5,.7],[.2,.9,.1,.5,.6,.3]),
                      ('lollipop',[1]*5,[.3]*5)):
        for e in (.05, .01):
            print(f"   {nm:9s} {e}: {direct(net(nm),d,e,fr):.8f} {integral(net(nm),d,e,np.array(fr))[0]:.8f}")
    print("2. (R0-1)*integral [-> 0] and integral of E^2 [parallel -> 0; other -> positive]")
    for e in (1e-1,1e-2,1e-3):
        A = net('star6'); o = np.ones(6); sd = np.array([.2,.9,.1,.5,.6,.3])
        print(f"   eps={e}: eps*I(general)={e*integral(A,o,e,sd)[0]:.3e}  E^2 parallel={integral(A,o,e,.3,power=2)[0]:.3e}"
              f"  E^2 general={integral(A,o,e,sd,power=2)[0]:.5f}")
    print("3. K2, cures (1,2), xi(0)=0: sup_t E.  Theorem 3 claims <= sigma*eps with sigma fixed")
    d = np.array([1.,2.]); B0 = net('K2'); k = formula(B0, d, .3)[3]
    x = d**-.5/np.linalg.norm(d**-.5); s = np.sum(d*x*x)
    print("   predicted slope of sup E/eps in log(1/c0): s*K_f/4 =", s*k['Kf']/4)
    for e in (1e-2,1e-3,1e-4):
        r = [supremum(B0,d,e,lc)[0]/e for lc in (np.log(.3), np.log(e), 2*np.log(e), 6*np.log(e))]
        print(f"   eps={e}: sup E/eps for c0 = .3, eps, eps^2, eps^6:", np.round(r, 4))
    sK = s*k['Kf']
    for e, K in ((1e-2,1), (1e-2,10), (1e-2,100), (1e-3,1), (1e-3,10), (1e-3,40)):
        print(f"   eps={e}, c0=exp(-{K}/eps): sup E = {supremum(B0,d,e,-K/e)[0]:.4f}, predicted limit tanh(s*K_f*{K}/4) = {np.tanh(sK*K/4):.4f}")
    print("   same with equal cures on the path P3 (no drift expected)")
    for e in (1e-2,1e-3,1e-4):
        r = [supremum(net('P3'),[1,1,1],e,lc)[0]/e for lc in (np.log(.3), np.log(e), 6*np.log(e), -1/e)]
        print("  ", e, np.round(r,5))

#!/usr/bin/env python3
"""Referee checks, written without using any author code.

State: X = v/||v_inf||, v_inf = a*om.  X = c*om + z, z orthogonal to om.
Integrated variables are the *deviations*, so no digits are lost for small
eps:   z,  and  D = logit(c) - logit(q)  (q = the logistic factor in (20)).
v_inf and the principal eigenpair are found by Newton / eigh, w by its formula.
The integral of the normalised error is carried as an extra ODE variable.
"""
import sys
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.linalg import eigh, expm

def setup(B0, d, eps):
    """Scale B0 so that rho(S^-1 B)=1+eps, S=diag(d)."""
    h = 1/np.sqrt(d)
    lam, V = eigh(h[:,None]*B0*h[None,:])
    B = B0*(1+eps)/lam[-1]
    x1 = h*V[:,-1]; x1 = x1/np.linalg.norm(x1); x1 *= np.sign(x1.sum())
    w = eps*np.sum(d*x1**2)
    y = x1*np.sum(d*x1**2)/np.sum(d*x1**3)          # v_inf/eps, first guess
    for _ in range(60):
        By = B@y
        r = (By-d*y)/eps - y*By
        J = (B-np.diag(d))/eps - np.diag(By) - y[:,None]*B
        s = np.linalg.solve(J, r); y = y-s
        if np.linalg.norm(s) < 1e-13: break
    assert np.all(y > 0)
    v = eps*y; a = np.linalg.norm(v)
    return B, x1, w, v, a, v/a

def integral(B0, d, eps, frac=None, seed=None, rtol=1e-10, power=1):
    """frac: v(0)=frac*v_inf componentwise (vector or scalar)."""
    d = np.asarray(d, float); B, x1, w, vinf, a, om = setup(B0, d, eps)
    N = len(d)
    X0 = om*np.broadcast_to(np.asarray(frac, float), (N,))
    p = om@X0; z0 = X0-p*om
    A = B-np.diag(d); Bom = B@om
    th = np.sum(om**2*Bom); gfull = om*Bom; g = gfull-om*th
    h = B@(om**2); h = h-om*(om@h)
    # a*theta - w computed stably: A x1 = eps S x1
    e = om-x1; drift = 2*eps*(e@(d*x1)) + e@(A@e)
    assert abs(drift-(a*th-w)) < 1e-11
    l0 = np.log(p)-np.log1p(-p)
    sg = lambda y: 1/(1+np.exp(-y)) if y > 0 else np.exp(y)/(1+np.exp(y))
    def rhs(t, s):
        z, D = s[:N], s[N]
        lc = l0+w*t+D; c, c1 = sg(lc), sg(-lc); lq = l0+w*t
        q, q1 = sg(lq), sg(-lq)
        nl = om*(B@z)+z*Bom; zz = z*(B@z)
        dz = A@z + a*c*c1*g - a*c*nl - a*zz
        dz = dz-om*(om@dz)
        F = c1*(g@z)-c*(h@z)-om@zz
        dD = drift + a*F/(c*c1)
        # c-q = sinh-type formula, no cancellation
        diff = c*q1-q*c1 if abs(D) > 1e-3 else c*q1*(-np.expm1(-D))
        E = np.hypot(np.linalg.norm(z), diff)
        return np.r_[dz, dD, E**power]
    T = (26+max(0, -l0))/w     # 1-c ~ 5e-12 here; the tail left out is ~1e-11
    s0 = np.r_[z0, 0, 0]; tot = 0; sup = 0
    for t0, t1 in [(0, 60/np.min(d)), (60/np.min(d), T)]:
        sol = solve_ivp(rhs, (t0, t1), s0, method='LSODA', rtol=rtol,
                        atol=[1e-15]*N+[1e-13, 1e-12])
        assert sol.success, sol.message
        s0 = sol.y[:,-1]
        lq = l0+w*sol.t; f = np.vectorize(sg)
        sup = max(sup, np.max(np.hypot(np.linalg.norm(sol.y[:N], axis=0),
                                f(lq+sol.y[N])-f(lq))))
    return s0[-1], sup

def formula(B0, d, frac):
    """Limit in Theorem A of EXTENSION.md."""
    d = np.asarray(d, float); N = len(d); h = 1/np.sqrt(d)
    lam, V = eigh(h[:,None]*B0*h[None,:]); B = B0/lam[-1]
    x = h*V[:,-1]; x = np.abs(x)/np.linalg.norm(x)
    Q = np.eye(N)-np.outer(x, x); M = np.diag(d)-B
    G = np.linalg.pinv(M, rcond=1e-10)
    s = np.sum(d*x**2); th = np.sum(d*x**3)
    f = Q@(d*x); g = Q@(d*x**2); hh = Q@(B@x**2)
    z = x*np.broadcast_to(np.asarray(frac, float), (N,))
    p = x@z; u = Q@z
    mu, U = eigh(M); uh = U.T@u; uh[0] = 0
    fast = 0.; J0 = 0.
    if np.linalg.norm(u) > 1e-12:
        fast = quad(lambda t: np.linalg.norm(np.exp(-mu*t)*uh), 0, np.inf,
                    epsabs=1e-12, limit=500)[0]
        K = U.T@(x[:,None]*B)@U
        den = mu[:,None]+mu[None,:]; den[0,0] = 1
        J0 = (((1-p)*g-p*hh)@G@u - uh@(K/den)@uh)/(p*th)
    kg = np.linalg.norm(G@g)/th
    Kf = f@G@f/s**2; Kg = (g+hh)@G@g/th**2
    H = lambda q: J0/(1-p)+Kf*np.log(q*(1-p)/(p*(1-q)))-Kg*np.log((1-p)/(1-q))
    slow = quad(lambda q: np.hypot(kg, H(q)), p, 1, epsabs=1e-11, limit=500)[0]
    return fast+slow, fast, slow, dict(p=p, kg=kg, Kf=Kf, Kg=Kg, J0=J0)

def show(name, B0, d, frac, epss=(1e-1, 1e-2, 1e-3, 1e-4)):
    v = [integral(B0, d, e, frac)[0] for e in epss]
    F, fa, sl, k = formula(B0, d, frac)
    print(f"{name:42s} "+" ".join(f"{x:.6f}" for x in v)+f" | formula {F:.6f} = {fa:.6f}+{sl:.6f}")
    return v[-1]-F

def net(name):
    def E(n, es):
        A = np.zeros((n, n))
        for i, j in es: A[i, j] = A[j, i] = 1
        return A
    return {'K2': E(2, [(0,1)]), 'loops2': np.ones((2,2)),
      'C5': E(5, [(i,(i+1)%5) for i in range(5)]),
      'C6': E(6, [(i,(i+1)%6) for i in range(6)]),
      'K4': np.ones((4,4))-np.eye(4),
      'Petersen': E(10, [(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(5+i,5+(i+2)%5) for i in range(5)]),
      'P3': E(3, [(0,1),(1,2)]), 'star6': E(6, [(0,i) for i in range(1,6)]),
      'lollipop': E(5, [(0,1),(1,2),(0,2),(2,3),(3,4)])}[name]

def author_formula(P, z):
    """Independent evaluation of proof.md Part III (S=I, row sums one)."""
    N = len(z); p = z.mean(); u = z-p
    Y = lambda t: expm((P-np.eye(N))*t)@u
    a = quad(lambda t: np.linalg.norm(Y(t)), 0, 80, limit=400)[0]/np.sqrt(N)
    b = quad(lambda t: Y(t)@P@Y(t), 0, 80, limit=400)[0]/(N*p)
    return a+abs(b)

if __name__ == '__main__':
    print("columns: eps = 1e-1 1e-2 1e-3 1e-4")
    print("== two-node example, claimed 3/8 =", 3/8)
    show("K2 seed (1,0)", net('K2'), [1,1], [1,0])
    print("== all-ones matrix with loops (2021 Theorem 4), claimed 1/2")
    show("loops2 seed (1,0)", net('loops2'), [1,1], [1,0])
    print("== regular networks, unit cures, random seeds")
    rng = np.random.default_rng(5)
    for n in ('C5','C6','K4','Petersen'):
        A = net(n); N = len(A)
        for kind, z in (('random', rng.random(N)), ('one node', np.eye(N)[0])):
            show(f"{n} {kind}", A, np.ones(N), z)
            print("      proof.md Part III formula:", round(author_formula(A/A.sum(1)[0], z), 6))
    print("== seeds exactly parallel to v_inf")
    show("C6 parallel 0.3", net('C6'), np.ones(6), .3)
    for n in ('P3','star6','lollipop'):
        for p in (.01, .3, .9):
            show(f"{n} unit cures parallel {p}", net(n), np.ones(len(net(n))), p)
    show("K2 cures (1,2) parallel 0.3", net('K2'), [1,2], .3)
    show("K2 cures (1,2) parallel 0.01", net('K2'), [1,2], .01)
    print("== irregular networks, heterogeneous cures, random seeds")
    for n in ('P3','star6','lollipop'):
        N = len(net(n)); show(f"{n} random cures and seed", net(n), .5+rng.random(N), rng.random(N))

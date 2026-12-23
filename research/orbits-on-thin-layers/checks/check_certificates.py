#!/usr/bin/env python3
"""Exact check of the explicit spacetimes in proof.md. Needs sympy only.
Everything is recomputed from the metric; nothing is imported from the search scripts.
Conventions: n points away from the layer into M+, K_ab = nabla_a n_b, reflection-symmetric
doubling unless stated, so [K] = 2K+ and 8 pi S_ab = -([K_ab] - h_ab [K]).
Exit code 0 only if every check passes. Work by Anthropic Claude."""
import json, sys
import sympy as sp
Q = sp.Rational
fails = 0
def ok(name, cond):
    global fails
    print(("PASS " if cond else "FAIL ") + name)
    if not cond: fails += 1

def christoffel(g, X):
    gi = g.inv(); n = len(X)
    return [[[sp.simplify(sum(gi[i, l]*(sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l]))
             for l in range(n))/2) for k in range(n)] for j in range(n)] for i in range(n)]
def ricci(g, X):
    G = christoffel(g, X); n = len(X)
    return sp.Matrix(n, n, lambda j, k: sp.simplify(
        sum(sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k]) for i in range(n))
        + sum(G[i][i][l]*G[l][j][k] - G[i][k][l]*G[l][j][i] for i in range(n) for l in range(n))))
def second_form(g, X, emb, Y, conormal, sub):
    """K_ab = -n_mu (d_a d_b X^mu + Gamma^mu_{al be} X^al_a X^be_b), conormal un-normalised, pointing into M+."""
    G = christoffel(g, X); n = len(X); m = len(Y)
    gi = g.inv(); norm2 = sp.simplify((conormal.T*gi*conormal)[0].subs(sub))
    d = [[sp.diff(emb[mu], y) for y in Y] for mu in range(n)]
    def e(a, b):
        return -sum(conormal[mu].subs(sub)*(sp.diff(emb[mu], Y[a], Y[b]) + sum(
            G[mu][al][be].subs(sub)*d[al][a]*d[be][b] for al in range(n) for be in range(n))) for mu in range(n))
    K = sp.Matrix(m, m, lambda a, b: sp.simplify(e(a, b)))
    h = sp.Matrix(m, m, lambda a, b: sp.simplify(sum(g[al, be].subs(sub)*d[al][a]*d[be][b]
                                                    for al in range(n) for be in range(n))))
    return K, h, norm2          # true K is K/sqrt(norm2)
def positive_on(expr, x, lo, hi, open_lo=False):
    """expr rational in x, no zero or pole on [lo,hi] (or (lo,hi]) and positive at hi."""
    num, den = sp.fraction(sp.cancel(sp.together(expr)))
    for p in (sp.Poly(num, x), sp.Poly(den, x)):
        if p.is_zero: return False
        c = p.count_roots(lo, hi)
        if open_lo and p.eval(lo) == 0: c -= 1
        if c: return False
    return bool((num/den).subs(x, hi) > 0)

def check_tip(c):
    R, z, t, ph = sp.symbols('R z t phi', real=True); Rp = sp.Symbol('R', positive=True)
    a, b, cc, Rm = (Q(c[k]) for k in ('a', 'beta', 'c', 'R_max'))
    U = a*(R**2/2 - z**2) + b*(Q(3, 2)*z*R**2 - z**3)
    k = sp.sympify(c['k'], locals={'R': R, 'z': z}, rational=True)
    X = [t, R, z, ph]
    g = sp.diag(-sp.exp(2*U), sp.exp(2*k - 2*U), sp.exp(2*k - 2*U), R**2*sp.exp(-2*U))
    ok("tip: bulk is vacuum", ricci(g, X) == sp.zeros(4, 4))
    ok("tip: axis regular (k=0 at R=0)", sp.expand(k.subs(R, 0)) == 0)
    s = sp.Symbol('s', real=True); emb = [t, s, cc*s**2, ph]; sub = {R: s, z: cc*s**2}
    K, h, n2 = second_form(g, X, emb, [t, s, ph], sp.Matrix([0, -2*cc*R, 1, 0]), sub)
    ok("tip: K diagonal", all(K[i, j] == 0 for i in range(3) for j in range(3) if i != j))
    # orthonormal-frame values without the common positive factor exp(2U-2k)/sqrt(n2)
    w = sp.exp((2*k - 2*U).subs(sub))
    kt, ks, kp = (sp.simplify(w*K[i, i]/(e*h[i, i])) for i, e in ((0, -1), (1, 1), (2, 1)))
    ok("tip: frame components are rational in s", all(e.is_rational_function(s) for e in (kt, ks, kp)))
    ok("tip: Q(static,static) > 0 for 0 < s <= R_max", positive_on(-kt, s, 0, Rm, True))
    ok("tip: Q(static,static) = 0 at the tip", sp.limit(kt, s, 0) == 0)
    ok("tip: Q_tt + Q_ss > 0 on [0,R_max]", positive_on(-kt - ks, s, 0, Rm))
    ok("tip: Q_tt + Q_pp > 0 on [0,R_max]", positive_on(-kt - kp, s, 0, Rm))
    tr = -kt + ks + kp                       # h^ab K_ab
    # 8 pi S = -2 (K - h trK): sigma=S_tt, P_i=S_ii  (times pi)
    sig = -Q(1, 4)*(kt + tr); Ps = -Q(1, 4)*(ks - tr); Pp = -Q(1, 4)*(kp - tr)
    ok("tip: sigma and P at the tip", [sp.limit(e, s, 0) for e in (sig, Ps, Pp)] ==
       [Q(c['sigma_times_pi_at_tip']), Q(c['P_times_pi_at_tip']), Q(c['P_times_pi_at_tip'])]
       and sp.limit(n2, s, 0) == 1 and sp.limit(w, s, 0) == 1)
    ok("tip: dominant energy condition", all(positive_on(sig + e*p, s, 0, Rm) for e in (1, -1) for p in (Ps, Pp)))
    ax = sp.Poly(-U.subs(R, 0)/z**2, z)
    ok("tip: U < 0 on the axis for 0 < z <= 1/20, U'(0)=0, U''(0)<0",
       positive_on(ax.as_expr(), z, 0, Q(1, 20)) if ax.degree() > 0 else ax.as_expr() > 0)
    ok("tip: static particle is a strict minimum of the lapse inside S",
       sp.diff(U.subs({z: cc*R**2}), R, 2).subs(R, 0) > 0)

def check_disk(c):
    t, r, z, ph = sp.symbols('t r z phi', real=True); f, x = sp.symbols('f x', positive=True)
    m, a, r0 = Q(c['m']), Q(c['a']), Q(c['r0'])
    A = lambda q: ((1 - m/(2*q))/(1 + m/(2*q)))**2
    C = lambda q: (1 + m/(2*q))**4
    # vacuum: isotropic Schwarzschild in spherical coordinates (translation does not change this)
    q, th = sp.symbols('q theta', positive=True)
    g = sp.diag(-A(q), C(q), C(q)*q**2, C(q)*q**2*sp.sin(th)**2)
    ok("disk: bulk is vacuum", ricci(g, [t, q, th, ph]) == sp.zeros(4, 4))
    ok("disk: horizon lies behind the layer (m/2 < a)", 0 < m/2 < a)
    # On z=0: d/dz of g(rho) = g'(rho) a/rho, n = d_z/sqrt(C). Common factor (a/rho) m/(2 rho^2)/sqrt(C) > 0 removed.
    df = lambda F: sp.diff(F, f)*(-1)        # d f/d rho = -f/rho, factor f/rho removed
    Af = ((1 - f)/(1 + f))**2; Cf = (1 + f)**4
    kt = sp.cancel(-df(Af)/(2*Af)); ks = sp.cancel(df(Cf)/(2*Cf))
    tr = -kt + 2*ks; sig = -(kt + tr); P = -(ks - tr); fm = m/(2*a)
    for nm, e in (("sigma > 0", sig), ("sigma + 2P > 0", sig + 2*P), ("sigma + P > 0", sig + P),
                  ("sigma - P > 0", sig - P), ("Q(static) > 0", -kt), ("Q_tt+Q_ii > 0", -kt - ks)):
        ok("disk: %s for all 0 <= f <= m/2a" % nm, positive_on(e, f, 0, fm) if sp.cancel(e).free_symbols else e > 0)
    H = (x**2 - a**2)*C(x); q0 = sp.sqrt(r0**2 + a**2); L2, E2 = Q(c['L2']), Q(c['E2'])
    V = A(x)*(1 + L2/H)
    ok("disk: circular orbit (V = E^2, V' = 0)", V.subs(x, q0) == E2 and sp.diff(V, x).subs(x, q0) == 0)
    ok("disk: radially unstable (V'' < 0) and E^2 > 1", sp.diff(V, x, 2).subs(x, q0) < 0 and E2 > 1)
    y = sp.Symbol('y')                       # y = 1/rho in (0, 1/rho0)
    W = sp.cancel(sp.cancel((E2 - V).subs(x, 1/y))/(y - 1/q0)**2)
    ok("disk: V < E^2 for every larger radius", positive_on(W, y, 0, 1/q0))

def check_taub(c):
    t, X, Y, s = sp.symbols('t x y zeta', positive=True); p = Q(c['p'])
    g = sp.diag(-s**(-2*p), s**(4*p), s**(4*p), 1)
    ok("taub: + side is vacuum", ricci(g, [t, X, Y, s]) == sp.zeros(4, 4))
    # S at zeta=1, M+ is zeta<1, so d/dl = -d/dzeta; M- is flat with K-=0
    kt, kx = [sp.simplify(e).subs(s, 1) for e in (sp.diff(g[0, 0], s)*(-1)/2/s**(-2*p), sp.diff(g[1, 1], s)*(-1)/2/s**(4*p))]
    tr = -kt + 2*kx; sig8 = -(kt + tr); P8 = -(kx - tr)
    ok("taub: sigma, P", (sig8/4, P8) == (Q(c['two_pi_sigma']), Q(c['eight_pi_P'])))
    ok("taub: strict SEC and DEC", sig8 + 2*P8 > 0 and sig8 + P8 > 0 and sig8 > 0 and sig8 >= abs(P8))
    ok("taub: K+ pushes every timelike u back to S", kt < 0 and kt + kx < 0)
    ok("taub: K+ + K- is not zero", kt != 0)

def check_precession(c):
    k0, c0, c1, v2 = (Q(c[k]) for k in ('k0', 'kappa0', 'kappa1', 'speed2'))
    w = sp.Symbol('w', real=True)            # w = cos^2(latitude angle theta) in [0,1]
    kap = c0 + c1*w
    sig, P = 4*kap, 2*(k0 - kap)             # times 8 pi
    pos = lambda e: min(e.subs(w, 0), e.subs(w, 1)) > 0   # affine in w
    ok("precession: strict SEC", pos(sig + 2*P + 0*w) and pos(sig + P))
    ok("precession: DEC", pos(sig + P) and pos(sig - P))
    t, th, ph, l = sp.symbols('t theta phi l', real=True); ka = c0 + c1*sp.cos(th)**2
    h = sp.diag(-(1 + k0*l)**2, (1 - ka*l)**2, (1 - ka*l)**2*sp.sin(th)**2)
    K = (sp.diff(h, l)/2).subs(l, 0)
    ok("precession: K+ from the metric", sp.simplify(K - sp.diag(-k0, -ka, -ka*sp.sin(th)**2)) == sp.zeros(3, 3))
    # torque about a horizontal axis, averaged over the great circle of inclination i:
    # slow Hamiltonian <a^{2/3}>, a = k0(1+v^2) + (c0 + c1 sin^2 i sin^2 s) v^2; precession rate ~ d<a^{2/3}>/dcos i
    a_min = min(k0*(1 + v2) + v2*c0, k0*(1 + v2) + v2*(c0 + c1))
    ok("precession: a > 0 and da/d(sin^2 i) = c1 v^2 sin^2 s has one sign, so <a^{2/3}> is strictly monotone in i",
       a_min > 0 and c1*v2 != 0)

def main(path):
    c = json.load(open(path))
    for name, fn in (("tip", check_tip), ("disk", check_disk), ("taub", check_taub), ("precession", check_precession)):
        try: fn(c[name])
        except Exception as e: ok("%s: raised %s: %s" % (name, type(e).__name__, e), False)
    print("ALL PASS" if fails == 0 else "%d FAILED" % fails)
    return 1 if fails else 0
if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "certificates.json"))

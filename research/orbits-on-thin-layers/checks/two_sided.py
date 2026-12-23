#!/usr/bin/env python3
"""Checks for Theorem A of two-sided-and-equality.md. Work by Anthropic Claude.
1. Round shell, flat inside and Schwarzschild outside: one-sided forces, the junction identity,
   the speed limit and its form in angular momentum (exact, sympy).
2. Different forces on the two sides: over one flight above and one below the layer, eta^3 A is
   kept up to a relative error of order eta^2, A = 1/a_plus + 1/a_minus (numerical, an illustration).
Altered statements are tried as well and must fail."""
import sys
from math import sin, cos, sqrt
import sympy as sp

bad = 0
def report(name, ok):
    global bad
    bad += not ok
    print(("ok    " if ok else "FAIL  ") + name)

# ---------- 1. the shell
M, R, v, r, P = sp.symbols("M R v r P", positive=True)
f = 1 - 2*M/r
fR = f.subs(r, R)
def K(gtt, groot):
    """K = half the normal derivative, orthonormal frame, components on (static)^2 and (angular)^2."""
    kt = groot*sp.diff(gtt, r)/(2*(-gtt))          # h_tt = gtt, unit static vector has -gtt (u^t)^2 = 1
    ka = groot*sp.diff(r**2, r)/(2*r**2)
    return sp.simplify(kt.subs(r, R)), sp.simplify(ka.subs(r, R))
Kin, Kout = K(sp.Integer(-1), sp.Integer(1)), K(-f, sp.sqrt(f))
g2 = 1/(1 - v**2)
a_out = -(Kout[0] + v**2*Kout[1])*g2
a_in = (Kin[0] + v**2*Kin[1])*g2
jt, ja = Kout[0] - Kin[0], Kout[1] - Kin[1]
trace = -jt + 2*ja
sigma8, press8 = -(jt + trace), -(ja - trace)      # 8 pi S_ab = -([K_ab] - h_ab [K]), h_tt = -1
S8 = -sigma8 + 2*press8
Q8 = (sigma8 + v**2*press8)*g2 + S8/2              # Q = S_ab - h_ab S/2, h(u,u) = -1
def zero(x): return sp.simplify(sp.together(x)) == 0
def shell(limit, momentum):
    """limit: claimed bound for v^2; momentum: claimed bound for L^2."""
    v2 = sp.Symbol("v2")
    root = sp.solve(sp.numer(sp.together((a_out*(1 - v**2)).subs(v, sp.sqrt(v2)))), v2)
    one = len(root) == 1 and zero(root[0] - limit)
    two = zero(R**2*limit/(1 - limit) - momentum)
    return one and two
report("inner force a_minus = v^2/((1-v^2)R)", zero(a_in - v**2*g2/R))
report("outer force a_plus as printed", zero(a_out - (M/(R*sp.sqrt(fR)) - sp.sqrt(fR)*v**2)*g2/R))
report("a_plus + a_minus = 8 pi Q(u,u)", zero(a_out + a_in - Q8))
report("outer force vanishes at v^2 = M/(R-2M), that is L^2 = M R^2/(R-3M)",
       shell(M/(R - 2*M), M*R**2/(R - 3*M)))
report("altered limit M/(R-3M) is rejected", not shell(M/(R - 3*M), M*R**2/(R - 3*M)))
report("altered momentum M R^2/(R-2M) is rejected", not shell(M/(R - 2*M), M*R**2/(R - 2*M)))
s = sp.Symbol("s", positive=True)                  # s = sqrt(f) in (0,1), M = R(1-s^2)/2
sub = lambda x: sp.simplify(x.subs(M, R*(1 - s**2)/2))
mean = (1 - s**2)/(2*s*(1 + s))                    # M/(R sqrt f (1 + sqrt f))
report("equal forces at v^2 = M/(R sqrt f (1+sqrt f))", zero(sub((a_out - a_in).subs(v, sp.sqrt(mean)))))
report("that speed is below the limit: limit - v^2 = (1-s)/(2 s^2) > 0",
       zero(sub(M/(R - 2*M)) - mean - (1 - s)/(2*s**2)))
ex = {M: 1, R: 5, v: sp.Rational(3, 5)}
val = [sp.simplify(x.subs(ex)) for x in (a_out, a_in, sigma8, press8, sigma8 + 2*press8, sigma8 - press8)]
report("M=1, R=5, v=0.6: outer force negative, inner positive, strict SEC, DEC",
       val[0] < 0 and all(x > 0 for x in val[1:]))
print("      a_plus = %.5f, a_minus = %.5f, 8 pi sigma = %.5f, 8 pi P = %.5f" % tuple(map(float, val[:4])))
val2 = [x.subs({M: 1, R: 5, v: sp.Rational(1, 2)}) for x in (a_out, a_in)]
report("altered speed v=0.5 is not an example of escape", bool(val2[0] > 0))

# ---------- 2. the bounce map with unequal forces
# H = p^2/2 + J + J^2/2 + a(theta,J)|l| + c(theta) l^2, own a and c on each side
SIDES = {+1: (lambda t, J: 2 + sin(t) + J*cos(t)/2, lambda t, J: cos(t) - J*sin(t)/2,
              lambda t, J: cos(t)/2, lambda t: .3*cos(2*t), lambda t: -.6*sin(2*t)),
         -1: (lambda t, J: 1 + .4*cos(2*t) + J, lambda t, J: -.8*sin(2*t),
              lambda t, J: 1., lambda t: -.2*sin(t), lambda t: -.2*cos(t))}
def flight(side, t, J, p):
    a, at, aJ, c, ct = SIDES[side]
    def F(y):
        t, J, l, p = y
        return (1 + J + aJ(t, J)*l, -(at(t, J)*l + ct(t)*l*l), p, -(a(t, J) + 2*c(t)*l))
    def step(y, h):
        k1 = F(y); k2 = F([u + h/2*k for u, k in zip(y, k1)])
        k3 = F([u + h/2*k for u, k in zip(y, k2)]); k4 = F([u + h*k for u, k in zip(y, k3)])
        return [u + h/6*(q1 + 2*q2 + 2*q3 + q4) for u, q1, q2, q3, q4 in zip(y, k1, k2, k3, k4)]
    y, h = [t, J, 0., p], 2*p/a(t, J)/400
    for _ in range(395): y = step(y, h)
    for _ in range(6): y = step(y, -y[2]/y[3])     # Newton steps onto l = 0
    assert abs(y[2]) < 1e-17
    return y[0], y[1], -y[3]
def drift(weight, t0, eta):
    """relative change of eta^3 weight(theta) over a flight above and a flight below, over eta^2"""
    t, J, p = flight(+1, t0, -1 + sqrt(1 - eta*eta), eta)
    t, J, p = flight(-1, t, J, p)
    return ((p/eta)**3*weight(t)/weight(t0) - 1)/eta**2
ap, am = (lambda t: SIDES[1][0](t, 0.)), (lambda t: SIDES[-1][0](t, 0.))
def bounded(weight):
    """A change of order eta^2 gives columns that settle; a change of order eta doubles them when eta is halved.
    So the largest entry must grow by less than a factor 1.5 while eta falls by 4."""
    rows = [[drift(weight, t0, e) for e in (.08, .04, .02, .01)] for t0 in (.3, 1.7, 2.9, 4.4, 5.6)]
    size = [max(abs(r[j]) for r in rows) for j in range(4)]
    return size[3] < 1.5*size[1], rows
ok, rows = bounded(lambda t: 1/ap(t) + 1/am(t))
report("eta^3 (1/a_plus + 1/a_minus) changes by O(eta^2) per pair of flights", ok)
for row in rows: print("      " + "  ".join("%9.4f" % x for x in row) + "   (eta = .08, .04, .02, .01)")
for name, w in (("1/a_plus alone", lambda t: 1/ap(t)), ("1/(a_plus + a_minus)", lambda t: 1/(ap(t) + am(t))),
                ("no weight", lambda t: 1.)):
    report("altered weight (%s) is rejected" % name, not bounded(w)[0])
print("TWO-SIDED CHECK " + ("PASSED" if not bad else "FAILED")); sys.exit(bool(bad))

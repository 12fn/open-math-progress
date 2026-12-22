#!/usr/bin/env python3
"""Symbolic check (sympy) of every algebraic identity used in proof.md.
Starts from the ODE itself. Needs sympy only. Exit code 0 means all passed."""
import sys
from sympy import (symbols, Rational as Q, Poly, expand, simplify, together, fraction,
                   diff, Matrix, factor, cancel, sqrt, solve)
bad = 0
def ck(name, ok):
    global bad
    print(("ok   " if ok else "FAIL ") + name)
    bad += (not ok)
def zero(e): return cancel(together(e)) == 0

k, sg, R = symbols('k sigma R', positive=True)
X = p11, p01, p12, t11, t02, t12, p03, t04 = symbols('p11 p01 p12 t11 t02 t12 p03 t04')
x = k**2; A = x+1; B = x+4
# HK8 model, Eq. (10) of the paper. Equation numbers are those of arXiv v2.
f = [-sg*A*p11 + sg*k/A*t11 + k/2*(x+3)/A*p01*p12 - 3*k/2*(x-5)/A*p12*p03,
     -sg*p01 - 3*k/4*p11*p12,
     -sg*B*p12 - sg*k/B*t12 - Q(1,2)*k**3/B*p11*p01 + 3*k/2*(x-8)/B*p11*p03,
     -A*t11 + R*k*p11 - k*p11*t02 - k/2*p01*t12 + 3*k/2*t12*p03,
     -4*t02 + k/2*p11*t11,
     -B*t12 - R*k*p12 + k/2*p01*t11 - 3*k/2*p03*t11 + 2*k*p12*t04,
     -9*sg*p03 + k/4*p11*p12,
     -16*t04 - k*p12*t12]
# 1. symmetries
g1 = [1,-1,-1,1,1,-1,-1,1]; g2 = [-1,1,-1,-1,1,-1,1,1]
for nm, g in (('first', g1), ('second', g2)):
    sub = {X[i]: g[i]*X[i] for i in range(8)}
    ck(f"{nm} sign symmetry commutes with the ODE",
       all(zero(f[i].subs(sub, simultaneous=True) - g[i]*f[i]) for i in range(8)))
# 2. general invariant quadratic V; cubic part of S
c = symbols('c1:12'); d1, d2, d3 = symbols('d1:4')
inv = []
mons = [(i,) for i in range(8)] + [(i, j) for i in range(8) for j in range(i, 8)]
for mm in mons:
    if all((g[mm[0]]*(g[mm[1]] if len(mm) == 2 else 1)) == 1 for g in (g1, g2)): inv.append(mm)
names = {(4,):c[0],(7,):c[1],(0,0):c[2],(1,1):c[3],(2,2):c[4],(3,3):c[5],(4,4):c[6],(5,5):c[7],
         (1,6):c[8],(6,6):c[9],(7,7):c[10],(0,3):d1,(2,5):d2,(4,7):d3}
ck("invariant monomials are the 11 of the paper plus three", set(inv) == set(names))
V = sum(co*(X[mm[0]]*(X[mm[1]] if len(mm) == 2 else 1)) for mm, co in names.items())
fV = expand(sum(f[i]*diff(V, X[i]) for i in range(8)))
P = Poly(fV, *X)
cub = {mo: cancel(co) for mo, co in P.terms() if sum(mo) == 3}
def e(*ix):
    v = [0]*8
    for i in ix: v[i] += 1
    return tuple(v)
ck("cubic coefficient of p11^2 t02 is -k d1", zero(cub[e(0,0,4)] + k*d1))
ck("cubic coefficient of p12^2 t04 is 2k d2", zero(cub[e(2,2,7)] - 2*k*d2))
ck("cubic coefficient of p11 t11 t04 is k d3/2 (d1=d2=0)", zero(cub[e(0,3,7)].subs({d1:0,d2:0}) - k*d3/2))
z = {d1:0, d2:0, d3:0}
rest = {mo: cancel(co.subs(z)) for mo, co in cub.items()}
rest = {mo: co for mo, co in rest.items() if co != 0}
c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11 = c
rel4 = 6*c4 - c9 - 4*(3+x)/A*c3 + 4*x/B*c5
rel10 = Q(2,3)*c10 - c9 - 4*(x-5)/A*c3 + 4*(x-8)/B*c5
want = {e(0,3,4): k*(c7-2*c6), e(2,5,7): 2*k*(2*c8-c11), e(1,3,5): k*(c8-c6), e(3,5,6): 3*k*(c6-c8),
        e(0,1,2): -k/4*rel4, e(0,2,6): 3*k/4*rel10}
ck("remaining cubic terms vanish exactly under relations (41)",
   set(want) == set(rest) and all(zero(rest[m_]-want[m_]) for m_ in want))
# 3. S after elimination equals the four blocks
S0, U = symbols('S0 U')
el = {c6:c8, c7:2*c8, c11:2*c8, c4:solve(rel4, c4)[0], c10:solve(rel10, c10)[0]}
Phi = 1 + (2*t02+4*t04)/R
S = expand(U - Phi - fV.subs(z).subs(el))
w = c8
Q1 = Matrix([[2*sg*A*c3, -k/2*(c1/2+2*R*w+2*sg*c3/A)],[0, 2*A*w]]); Q1[1,0]=Q1[0,1]
a_ = c9+4*(3+x)/A*c3-4*x/B*c5; b_ = c9+4*(x-5)/A*c3-4*(x-8)/B*c5
Q2 = Matrix([[sg/3*a_, 5*sg*c9],[5*sg*c9, 27*sg*b_]])
Q3 = Matrix([[2*sg*B*c5, k/2*(c2+2*R*w+2*sg*c5/B)],[0, 2*B*w]]); Q3[1,0]=Q3[0,1]
Q4 = Matrix([[U-1, 2*c1-1/R, 8*c2-2/R],[2*c1-1/R,16*w,0],[8*c2-2/R,0,64*w]])
def qf(M, v): v = Matrix(v); return (v.T*M*v)[0]
ck("S equals the sum of the four blocks (45)",
   zero(S - qf(Q1,[p11,t11]) - qf(Q2,[p01,p03]) - qf(Q3,[p12,t12]) - qf(Q4,[1,t02,t04])))
# 4. shear test vector
ck("shear block at (-27,1) = 216 sigma [(5x+11)c3/A - (5x-4)c5/B]",
   zero(qf(Q2,[-27,1]) - 216*sg*((5*x+11)*c3/A-(5*x-4)*c5/B)))
# 5. lower bound: S at the test states
u, v, m, tau, r, rho = symbols('u v m tau r rho', positive=True)
L1 = A**3/x; L2 = B**3/x
s = A**2/k*u; t = B**2/k*v
X2 = 8*tau/(k*s); Y2 = 8*tau*m/(k*t)          # psi11^2, psi12^2
b1 = Q1[0,0]*X2 + 2*Q1[0,1]*s*X2 + Q1[1,1]*s**2*X2
b3 = Q3[0,0]*Y2 - 2*Q3[0,1]*t*Y2 + Q3[1,1]*t**2*Y2
b4 = U-1 + 2*tau*(2*c1-1/R) + tau*m*(8*c2-2/R) + 16*w*tau**2 + 16*w*tau**2*m**2
lin = expand(together(b1+b3+b4))
ck("c1 and c2 cancel from the averaged test", zero(diff(lin,c1)) and zero(diff(lin,c2)))
ck("coefficient of c8 is 16 tau[tau(1+m^2) + L1 u + m L2 v - R(1+m)]",
   zero(diff(lin,c8) - 16*tau*(tau*(1+m**2)+L1*u+m*L2*v-R*(1+m))))
ck("coefficient of c3 is 16 sigma tau (1/u-1)/A", zero(diff(lin,c3) - 16*sg*tau*(1/u-1)/A))
ck("coefficient of c5 is 16 sigma tau m (1/v-1)/B", zero(diff(lin,c5) - 16*sg*tau*m*(1/v-1)/B))
ck("constant part is U-1-2 tau(1+m)/R", zero(lin.subs({c1:0,c2:0,c3:0,c5:0,c8:0}) - (U-1-2*tau*(1+m)/R)))
# choice of u, v; r^2=(5x-4)/(5x+11), rho^2=L2/L1
uu = r*(r+m*rho)/(r**2+m); vv = (r+m*rho)/(rho*(r**2+m))
ck("1-1/u = m(rho r - 1)/(r(r+m rho))", zero(1-1/uu - m*(r*rho-1)/(r*(r+m*rho))))
ck("1/v-1 = r(rho r - 1)/(r+m rho)", zero(1/vv-1 - r*(r*rho-1)/(r+m*rho)))
ck("m(1/v-1) = r^2 (1-1/u)", zero(m*(1/vv-1) - r**2*(1-1/uu)))
ck("u + m rho^2 v = (r+m rho)^2/(r^2+m)", zero(uu+m*rho**2*vv-(r+m*rho)**2/(r**2+m)))
# 6. quartic and stationarity
l = symbols('ell', positive=True)
g = (1+m)/(1+m**2)*(1+m-l*(r+m*rho)**2/(r**2+m))
q4 = l*rho*(rho+2*r-r**2*rho)-2
q3 = 2*(l*(r**2+2*r*rho-rho**2)-2*r**2)
q2 = 2*(1-r**4)-l*(rho-r)*(r**3+3*r**2*rho+3*r+rho)
q1 = 2*r**2*(2-l*(rho**2+2*r*rho-r**2))
q0 = r**2*(2*r**2-l*(r**2+2*r*rho-1))
q = q4*m**4+q3*m**3+q2*m**2+q1*m+q0
ck("g'(m) = q(m)/((1+m^2)^2 (r^2+m)^2)", zero(diff(g,m) - q/((1+m**2)**2*(r**2+m)**2)))
p_ = 1-l*(2*uu-uu**2); q_ = 1-l*rho**2*(2*vv-vv**2)      # P/R, Q/R
ck("(1+2m-m^2)Q - (m^2+2m-1)P = R q(m)/(r^2+m)^2",
   zero((1+2*m-m**2)*q_-(m**2+2*m-1)*p_ - q/(r**2+m)**2))
ck("2(1+m)^2 P/((1+2m-m^2)R) = 2g(m) modulo q(m)",
   zero(2*(1+m)**2/(1+2*m-m**2)*p_ - 2*g - (-2*m*(1+m)/((1+2*m-m**2)*(1+m**2)))*q/(r**2+m)**2))
ck("q(1) = -2 ell (r+rho)[(1-r)^3 + (rho-1)(3r^2+1)]",
   zero(q.subs(m,1) + 2*l*(r+rho)*((1-r)**3+(rho-1)*(3*r**2+1))))
ck("q(0) = 2 r^4 ell (1/ell - R'/L1)", zero(q0 - 2*r**4*l*(1/l-(Q(1,2)+rho/r-1/(2*r**2)))))
En = (rho-r)*(r**3+3*r**2*rho+3*r+rho)-(1-r**4)*(rho**2+2*r*rho-r**2)
ck("descartes: E = r^2[(3+r^2)rho^2 - 2r(1-r^2)rho - (2+r^2+r^4)]",
   zero(En - r**2*((3+r**2)*rho**2-2*r*(1-r**2)*rho-(2+r**2+r**4))))
y = symbols('y')
ck("... = (1-r)^3(1+r) + 2(rho-1)(3+r^2-r+r^3) + (3+r^2)(rho-1)^2",
   zero(((3+r**2)*rho**2-2*r*(1-r**2)*rho-(2+r**2+r**4)) - ((1-r)**3*(1+r)+2*(rho-1)*(3+r**2-r+r**3)+(3+r**2)*(rho-1)**2)))
# 7. explicit minimiser as sum of squares
a = 2*(1+m)/(1+m**2); b = m*a
S1,T1,W = symbols('S1 T1 W', positive=True)   # s, t, c8
co = {c8:W, c3:S1**2*W/sg, c5:T1**2*W/sg}
lin1 = 8*A*S1*W/k-4*R*W-4*S1**2*W/A ; lin2 = 4*B*T1*W/k-2*R*W-2*T1**2*W/B
ck("Q1 = 2A c8 [[s^2,-s],[-s,1]]", all(zero(z_) for z_ in (Q1.subs(co).subs(c1,lin1) - 2*A*W*Matrix([[S1**2,-S1],[-S1,1]]))))
ck("Q3 = 2B c8 [[t^2,t],[t,1]]", all(zero(z_) for z_ in (Q3.subs(co).subs(c2,lin2) - 2*B*W*Matrix([[T1**2,T1],[T1,1]]))))
mu = (5*x-4)*A/((5*x+11)*B)
c9v = 108*c5/(B*(5*x+11))
ck("Q2 = (20 sigma c5/(B(5x+11))) [[1,27],[27,729]] when c3 = mu c5, c9 as in (D.4)",
   all(zero(z_) for z_ in (Q2.subs(c9,c9v).subs(c3,mu*c5) - 20*sg*c5/(B*(5*x+11))*Matrix([[1,27],[27,729]]))))
ck("1/R - 2 c1 = 1/R + 8 c8 (R - L1(2u-u^2))", zero(-2*lin1.subs(S1,s) - 8*W*(R-L1*(2*u-u**2))))
ck("1/R - 4 c2 = 1/R + 8 c8 (R - L2(2v-v^2))", zero(-4*lin2.subs(T1,t) - 8*W*(R-L2*(2*v-v**2))))
ck("a^2+b^2 = 2(a+b)", zero(a**2+b**2-2*(a+b)))
ck("a-1 = (1+2m-m^2)/(1+m^2), b-1 = (m^2+2m-1)/(1+m^2)", zero(a-1-(1+2*m-m**2)/(1+m**2)) and zero(b-1-(m**2+2*m-1)/(1+m**2)))
ck("s^2 = mu t^2 iff u = r rho v", zero((s**2/t**2 - mu).subs(u, symbols('kap')*v) - (A**4*symbols('kap')**2/B**4 - mu)) and zero(mu*B**4/A**4 - (5*x-4)/(5*x+11)*L2/L1))
# 8. comparison with (D.1), and k'
h = (r+m*rho)**2/(r**2+m)
ck("d/dr (r+m rho)^2/(r^2+m) = 2m(r+m rho)(1-r rho)/(r^2+m)^2", zero(diff(h,r)-2*m*(r+m*rho)*(1-r*rho)/(r**2+m)**2))
M = Matrix([[1-l,1-l*rho],[1-l*rho,1-l*rho**2]])
ck("at r=1, g(m) is the Rayleigh quotient of [[1-l,1-l rho],[1-l rho,1-l rho^2]]",
   zero(g.subs(r,1)-((Matrix([[1,m]])*M*Matrix([1,m]))[0]/(1+m**2))))
D1 = 3-2*l+l-l*rho**2+sqrt((l*rho**2-l)**2+4*(1-l*rho)**2)
lam = (D1-1)/2
ck("(D.1) = 1 + 2(largest eigenvalue)", simplify(expand(lam**2-M.trace()*lam+M.det())) == 0)
X_ = symbols('X')
ck("k' equation: (5X-4)(X+4)^3-(5X+11)(X+1)^3 = 30X^3+144X^2+90X-267",
   expand((5*X_-4)*(X_+4)**3-(5*X_+11)*(X_+1)**3-(30*X_**3+144*X_**2+90*X_-267)) == 0)
# 9. third regime (k<=k'): lower bound with u=v=1
nn = symbols('n', positive=True); P0, Q0 = symbols('P0 Q0')
ma = (nn+2*Q0)/(nn+2*P0)
num, _ = fraction(together(2*(1+ma)*(P0+ma*Q0)/(1+ma**2) - (P0+Q0+nn)))
ck("third regime: m = (n+2Q0)/(n+2P0) gives P0+Q0+n when n^2 = 2(P0^2+Q0^2)",
   Poly(expand(num), nn).rem(Poly(nn**2-2*(P0**2+Q0**2), nn)).is_zero)
# 10. parametric form: q(m) = 0 is linear in R
beta = expand(-diff(q, l)); alpha = q.subs(l, 0)
ck("q(m) = 2(r^2+m)^2(1-m^2) - ell beta(m)", zero(q - (2*(r**2+m)**2*(1-m**2) - l*beta)))
ck("beta/(r^2+m)^2 = (1+2m-m^2)rho^2(2v-v^2) - (m^2+2m-1)(2u-u^2)",
   zero(beta/(r**2+m)**2 - ((1+2*m-m**2)*rho**2*(2*vv-vv**2) - (m**2+2*m-1)*(2*uu-uu**2))))
ck("at m=0 the parametric formula gives R/L1 = R'/L1",
   zero((beta/(2*(r**2+m)**2*(1-m**2))).subs(m,0) - (Q(1,2)+rho/r-1/(2*r**2))))
ck("at R=R': (r^2+2r rho-1) - r^2(rho^2+2r rho-r^2) = -(r rho-1)^2 - r^2(2 r rho-1-r^2)",
   zero((r**2+2*r*rho-1) - r**2*(rho**2+2*r*rho-r**2) + (r*rho-1)**2 + r**2*(2*r*rho-1-r**2)))
# 11. third regime: hand proof that the paper's V is feasible when k <= k'
al = 4*(3+x)/A*c3-4*x/B*c5; be = 4*(x-5)/A*c3-4*(x-8)/B*c5
reg3 = {c3: A*L1*c8/sg, c5: B*L2*c8/sg}
ck("9 alpha + beta = (8c8/sigma)[(5x+11)L1-(5x-4)L2]", zero((9*al+be).subs(reg3) - 8*c8/sg*((5*x+11)*L1-(5*x-4)*L2)))
ck("alpha + 9 beta = (8c8/sigma)[(5x-21)L1-(5x-36)L2]", zero((al+9*be).subs(reg3) - 8*c8/sg*((5*x-21)*L1-(5*x-36)*L2)))
a0, b0 = symbols('a0 b0'); c90 = 9*(a0+b0)/32
ck("with c9 = 9(alpha+beta)/32, det Q2 = (9 sigma^2/64)(9alpha+beta)(alpha+9beta)",
   zero(Q2.subs({c9: c9}).det() - (9*sg**2*(c9+al)*(c9+be)-25*sg**2*c9**2)) and
   zero((9*(c90+a0)*(c90+b0)-25*c90**2) - Q(9,64)*(9*a0+b0)*(a0+9*b0)))
ck("32(c9+alpha) = (9/2)(9alpha+beta) + (1/2)(alpha+9beta)",
   zero(32*(c90+a0) - Q(9,2)*(9*a0+b0) - Q(1,2)*(a0+9*b0)))
ck("Q1, Q3 singular in the third regime with the paper's c1, c2",
   zero(Q1.subs(reg3).subs(c1, 4*(L1-R)*c8).det()) and zero(Q3.subs(reg3).subs(c2, 2*(L2-R)*c8).det()))
print("failures:", bad); sys.exit(1 if bad else 0)

# Referee: symbolic derivation from the source's junction conditions; written before opening the authors' scripts.
import sympy as sp
r,m,rd,rdd,th=sp.symbols('r m rd rdd theta',positive=True)
# --- (0) extrinsic curvature of r=R(tau) in Schwarzschild, from scratch
f=1-2*m/r; F=sp.Function
T=sp.Symbol('T'); A=sp.sqrt(f+rd**2)           # f*tdot = A
td=A/f
g=sp.diag(-f,1/f,r**2,r**2*sp.sin(th)**2); X=[T,r,th,sp.Symbol('ph')]; gi=g.inv()
def G(l,a,b): return sum(gi[l,s]*(sp.diff(g[s,a],X[b])+sp.diff(g[s,b],X[a])-sp.diff(g[a,b],X[s])) for s in range(4))/2
u=[td,rd,0,0]; n=[-rd,td,0,0]                  # lower normal, pointing to larger r
tdd=sp.diff(td,r)*rd+sp.diff(td,rd)*rdd
acc=[tdd,rdd,0,0]
a4=[acc[l]+sum(G(l,i,j)*u[i]*u[j] for i in range(4) for j in range(4)) for l in range(4)]
Ktt=-sum(n[l]*a4[l] for l in range(4))         # K_tautau ; K^tau_tau = -K_tautau
Kthth=-sum(n[l]*G(l,2,2) for l in range(4))/r**2
print('norm n',sp.simplify(sum(gi[i,i]*n[i]**2 for i in range(4))),'u',sp.simplify(sum(g[i,i]*u[i]**2 for i in range(4))))
# n points to larger r: with outward normal, both exteriors contribute with the same sign
print('K^th_th - A/r =',sp.simplify(Kthth-A/r))
print('K^tau_tau-(rdd+f_r/2)/A =',sp.simplify(-Ktt-(rdd+sp.diff(f,r)/2)/A))
# --- (1) V'' by brute force from eq (17) of the source with sigma', sigma'' from (15),(20)-(22)
a,m1,m2,b,gam,R=sp.symbols('a m1 m2 beta2 gamma R',positive=True)
s0,s1,s2=sp.symbols('s0 s1 s2')
f1=1-2*m1/R; f2=1-2*m2/R
sg=s0+s1*(R-a)+s2*(R-a)**2/2
V=sp.Rational(1,2)*((f1+f2)/2-(f1-f2)**2/(8*sp.pi*R*sg)**2-(2*sp.pi*R*sg)**2)
U,W=sp.symbols('u v',positive=True)
sub={m1:a*(1-U**2)/2,m2:a*(1-W**2)/2}
S0=-(U+W)/(4*sp.pi*a)
P0=((sp.diff(f1,R)/(2*U)+sp.diff(f2,R)/(2*W)).subs(R,a).subs(sub))/(8*sp.pi)-S0/2
S1=-2/a*(P0+S0); pp=b*S1-gam; S2=2/a*(3/a*(P0+S0)-pp)
st={s0:S0,s1:S1,s2:S2}
f0=lambda e: sp.simplify(e.subs(R,a).subs(st).subs(sub))
print('V0',f0(V),' V1',f0(sp.diff(V,R)))
Vpp=f0(sp.diff(V,R,2))
L=1/U+1/W; H=(U**-3+3*U+W**-3+3*W)/4; D=(U+W)*(1-3*U*W)/(2*U*W)
print('general-gamma formula residual:',sp.simplify(L*a**2*Vpp-(8*sp.pi*a**2*gam-H+2*b*D)))
print('authors choice residual:',sp.simplify((L*a**2*Vpp).subs(gam,1/(sp.pi*a**2))-(8-H+2*b*D)))
print('exception:',sp.simplify(Vpp.subs(gam,1/(sp.pi*a**2)).subs({U:sp.Rational(1,3),W:1})))
# --- (2) follow-up: -p0' (static curve) in units 8 pi G=1, at eps=0,a=3m, vs H/a^2
z=1/sp.sqrt(3); print('2019 eq(30):', sp.simplify((H/9).subs({U:z,W:z})), '= 2sqrt3/9 ?', sp.simplify((H/9).subs({U:z,W:z})-2*sp.sqrt(3)/9))
# --- (3) higher order with completely general C^3 law
x=sp.Symbol('x'); k_tt,k_ttt,k_St,k_SS,k_Stt,k_SSt,k_SSS=sp.symbols('P_tt P_ttt P_St P_SS P_Stt P_SSt P_SSS')
c=sp.symbols('c1:5')
u0,v0=sp.Rational(1,3),sp.Integer(1); aS0=-(u0+v0); aP0=sp.nsimplify(sum((q+1/q) for q in(u0,v0))/4)
S=aS0+sum(c[i]*x**(i+1) for i in range(4)); dS=S-aS0
P=aP0+b*dS-4*x+k_tt*x**2/2+k_St*x*dS+k_SS*dS**2/2+k_ttt*x**3/6+k_Stt*x**2*dS/2+k_SSt*x*dS**2/2+k_SSS*dS**3/6
eq=sp.expand((1+x)*sp.diff(S,x)+2*(S+P)); sol={}
for i in range(4):
    e=eq.coeff(x,i).subs(sol); sol[c[i]]=sp.expand(sp.solve(e,c[i])[0])
S=S.subs(sol); t=1+x
F1=1-sp.Rational(8,9)/t; F2=sp.Integer(1)
Vx=sp.Rational(1,2)*((F1+F2)/2-(F1-F2)**2/(4*(t*S)**2)-(t*S)**2/4)
ser=sp.series(Vx,x,0,5).removeO()
for i in range(5): print('x^%d:'%i,sp.factor(ser.coeff(x,i)))
loc={k_tt:8,k_ttt:-24,k_St:0,k_SS:sp.Symbol('B2'),k_Stt:0,k_SSt:0,k_SSS:sp.Symbol('B3')}
print('local law 1/(pi r^2):',[sp.factor(ser.coeff(x,i).subs(loc)) for i in(3,4)],' b=5:',sp.factor(ser.coeff(x,4).subs(loc).subs(b,5)))
con={k:0 for k in(k_tt,k_ttt,k_St,k_SS,k_Stt,k_SSt,k_SSS)}
print('constant gamma0 law    :',[sp.factor(ser.coeff(x,i).subs(con)) for i in(3,4)],' b=6:',ser.coeff(x,4).subs(con).subs(b,6))

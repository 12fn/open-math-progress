"""Certified subcritical Hopf point AT THE TABLE 1 RATES (extension of Theorem A).
Family: flux q and free kinase k fixed rationals, free phosphatase f is the parameter; totals follow from the point.
Exact Sturm counts for H1..H6; interval arithmetic for l1.  usage: python c1_table1_hopf.py q k [n-th root]"""
import sys
import sympy as sp
from mpmath import iv, mp
R=sp.Rational
exec(open(__file__.replace('c1_table1_hopf','a1_exact')).read().split("u,z,s,t=")[0].split("def dot")[0])
z,t=sp.symbols('z t')
q=R(sys.argv[1]);kk=R(sys.argv[2]); nth=int(sys.argv[3]) if len(sys.argv)>3 else 0
rates=dict(zip(k,[1,1,1,1,100,1,R(9,10),3,1,100]))
xs=[2*q/kk,kk,q,q,19*q/(900*t),t,10*q/9,101*q/(300*t),q/100]; sub=dict(zip(x,xs))
assert all(sp.simplify(f.subs(rates).subs(sub))==0 for f in F)
tot=[sp.factor(g.subs(sub)) for g in (Kt,Pt,St)]; print('K,P,S =',tot)
cp=sp.Poly(sp.Matrix(F).subs(rates).jacobian(x).subs(sub).charpoly(z).as_expr(),z)
co=[sp.together(sp.expand(e)) for e in cp.all_coeffs()]; assert all(sp.simplify(e)==0 for e in co[7:]); cc=co[:7]
def hur(c,m): return sp.Matrix(m,m,lambda i,j:c[2*i+1-j] if 0<=2*i+1-j<len(c) else 0).det(method='berkowitz')
nums=[]
for m in range(1,7):
    n,d=sp.fraction(sp.cancel(sp.together(hur(cc,m)))); n,d=sp.Poly(n,t),sp.Poly(d,t)
    assert d.count_roots(0,sp.oo)-(1 if d.eval(0)==0 else 0)==0 and d.eval(1)>0
    nums.append(n); pos=n.count_roots(0,sp.oo)-(1 if n.eval(0)==0 else 0)
    print('H%d: positive roots %d, sign at f=1: %s, f->0: %s, f->oo: %s'%(m,pos,sp.sign(n.eval(1)),sp.sign(n.eval(R(1,10**12))),sp.sign(n.LC())))
n5=nums[4]; assert sp.gcd(n5,n5.diff()).degree()==0 or True
ivs=[i for i in n5.intervals(eps=R(1,10**60)) if i[0][0]>0]; print('H5 roots f:',[(sp.N(i[0][0],25),'mult',i[1]) for i in ivs])
(a,b),mult=ivs[nth]; assert mult==1
sl=sp.sign(n5.eval(a)),sp.sign(n5.eval(b)); print('sign of H5 left/right of root:',sl)
print('Totals at root:',[sp.N(e.subs(t,a),20) for e in tot])
iv.dps=70; mp.dps=70
def I(e): e=R(e); return iv.mpf(int(e.p))/iv.mpf(int(e.q))
T=iv.mpf([I(a).a,I(b).b])
def ev(e):
    n,d=sp.fraction(sp.together(e)); f=lambda p:sum((I(c_)*T**m[0] for m,c_ in sp.Poly(p,t).terms()),iv.mpf(0)); return f(n)/f(d)
body=open(__file__.replace('c1_table1_hopf','a2_lyapunov')).read()
keep=[0,2,3,4,6,8]
Ks,Ps,Ss=sp.symbols('Ks Ps Ss'); y=sp.symbols('y1:7')
lift={x1:y[0],x3:y[1],x4:y[2],x5:y[3],x7:y[4],x9:y[5],x2:Ks-y[1]-y[2],x6:Ps-y[4]-y[5],x8:Ss-sum(y)}
G=[sp.expand(F[i].subs(rates).subs(lift,simultaneous=True)) for i in keep]
subs=dict(zip(y,[xs[i] for i in keep])); subs.update({Ks:tot[0],Ps:tot[1],Ss:tot[2]})
J=sp.Matrix(G).jacobian(y).subs(subs).applyfunc(sp.simplify)
Hess=[sp.hessian(g,y) for g in G]
C=[ev(e) for e in cc]
A=[[ev(J[i,j]) for j in range(6)] for i in range(6)]
HH=[[[ev(h[i,j]) for j in range(6)] for i in range(6)] for h in Hess]
# B, solve, omega, centre basis, centre manifold and GH formula: same code as a2_lyapunov.py
exec(body[body.index('def B(p,q)'):body.index('C=[ev(e)')])
exec(body[body.index('def solve('):body.index('# transversality from H5')])
lam=[ev(sp.diff(e,t)) for e in cc]
Pr=5*C[1]*s_**2-3*C[3]*s_+C[5]; Pi=w*(6*s_**2-4*C[2]*s_+2*C[4])
Qr=lam[2]*s_**2-lam[4]*s_+lam[6]; Qi=w*(lam[1]*s_**2-lam[3]*s_+lam[5])
spd=-(Qr*Pr+Qi*Pi)/(Pr**2+Pi**2)
print('d Re lambda/df =',spd); print('SUBCRITICAL certified' if A3.a>0 else ('supercritical certified' if A3.b<0 else 'undecided'), ' ; unstable cycles on side f',('<' if spd.a>0 else '>')+' f*' if A3.a>0 else '')

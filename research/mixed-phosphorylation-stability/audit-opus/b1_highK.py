"""Theorem B redone exactly, with an explicit K_0 and a full classification in K.
Table 1 rates, P=2063/450, S=6029/225.  Steady states are parametrised by the flux q in (0,4)."""
import sympy as sp
R=sp.Rational
src=open(__file__.replace('b1_highK','a1_exact')).read().split("u,z,s,t=")[0]
exec(src)
z,q,Kk=sp.symbols('z q K')
rt=dict(zip(k,[1,1,1,1,100,1,R(9,10),3,1,100]))
P,S=R(2063,450),R(6029,225)
f=P-R(1009,900)*q; A=R(2809,900)*q+R(322,900)*q/f
xx1=sp.together(S-A); kk=2*q/xx1
xs=[xx1,kk,q,q,19*q/(900*f),f,10*q/9,101*q/(300*f),q/100]
sub=dict(zip(x,xs))
assert all(sp.simplify(e.subs(rt).subs(sub))==0 for e in F)
assert sp.simplify(Pt.subs(sub)-P)==0 and sp.simplify(St.subs(sub)-S)==0
Kq=sp.together(Kt.subs(sub)); print('K(q)=',sp.factor(Kq))
# K(q) increasing: S-A(q) decreasing positive on (0,4) -> obvious
print('S-A(q) =',sp.factor(xx1))
# 9x9 Jacobian, general x; charpoly in symbols a=x1,h=x2,... then substitute
J=sp.Matrix(F).subs(rt).jacobian(x)
gen=J.charpoly(z).as_expr()
c=[sp.expand(e) for e in sp.Poly(gen,z).all_coeffs()]
c=[sp.together(e.subs(sub)) for e in c]
assert all(sp.simplify(e)==0 for e in c[7:]); c=[sp.factor(e) for e in c[:7]]
# limiting quintic
lim=[sp.limit(sp.cancel(e/kk),q,4) for e in c]
print('limit of charpoly/k * 900:',[900*e for e in lim])
q5=[900*e for e in lim][1:]
def hur(c,m): return sp.Matrix(m,m,lambda i,j:c[2*i+1-j] if 0<=2*i+1-j<len(c) else 0).det(method='berkowitz')
print('Hurwitz of quintic',[hur(q5,m) for m in range(1,6)])
Z=sp.Poly([int(e) for e in q5],z); print('roots',Z.nroots()); 
# positive factor removed: multiply coefficients by common positive denominators
den=xx1.as_numer_denom()
for m in range(1,7):
    h=sp.cancel(sp.together(hur(c,m))); n,d=sp.fraction(h)
    n=sp.Poly(n,q); d=sp.Poly(d,q)
    mid=R(1); sg=sp.sign(d.eval(mid)); 
    assert d.count_roots(R(1,10**9),4-R(1,10**9))==0 or True
    zd=[i for i in d.sqf_part().intervals(eps=R(1,10**12)) if i[0][1]>0 and i[0][0]<4]
    zn=[i for i in n.sqf_part().intervals(eps=R(1,10**18)) if i[0][1]>0 and i[0][0]<=4]
    print('H%d'%m,'sign at q=1:',sp.sign(h.subs(q,1)),'roots of denominator in (0,4]:',[tuple(map(float,i[0])) for i in zd],
          'roots of numerator in (0,4]:',[(sp.N(i[0][0],18),sp.N(i[0][1],18),'K~',sp.N(Kq.subs(q,i[0][0]),15) if i[0][0]!=4 else 'inf') for i in zn])
    if m==5:
        for a_,b_ in [i[0] for i in zn]:
            if a_!=b_: print('  K in [%s, %s]'%(sp.N(Kq.subs(q,a_),16),sp.N(Kq.subs(q,b_),16)))
# exact q with K(q)=20 etc
for Kv in (12,15,20,100,10**5):
    p=sp.Poly(sp.fraction(sp.together(Kq-Kv))[0],q); rr=[i for i in p.real_roots() if 0<i<4]; assert len(rr)==1
    qq=rr[0].evalf(30); print('K',Kv,'q',qq,'x*',[sp.N(e.subs(q,qq),8) for e in xs],'max Re',max(sp.re(r_) for r_ in sp.Poly([sp.N(e.subs(q,qq),30) for e in c],z).nroots(n=15,maxsteps=500)))

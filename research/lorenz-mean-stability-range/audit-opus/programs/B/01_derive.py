"""Referee: independent derivation from the ORIGINAL Lorenz equations (x,y,z,r), exact arithmetic.
A. scaling, (1),(2),(3),(4),(6), r_H/omega facts, absorbing-ball estimate.
B. obstruction equations found from scratch: left null space of the Lie operator on even polynomials of degree<=4,
   over Q(s,b,q). No use of V_coeffs.txt. Compared with (E1),(E3),Lambda, and Theta extracted.
C. V_coeffs.txt checked in original variables."""
import os,sys
from sympy import *
from sympy.polys.matrices import DomainMatrix
s,b,q,x,y,z,k,mu,H,P,R,La,Th=symbols('s b q x y z k mu H P R La Th'); r=q+1
fx,fy,fz=s*(y-x),r*x-y-x*z,x*y-b*z
O=lambda f: diff(f,x)*fx+diff(f,y)*fy+diff(f,z)*fz
zero=lambda e: expand(numer(together(e)))==0
u=x**2/(b*q)-1; W=1-z/q; phi=u+2*s/b*W; d=2*s-b
# original-variable phrasing of X^2 etc: X^2=x^2/(bq), XD=(xy-x^2)/(bq), D^2=(y-x)^2/(bq)
XD=(x*y-x**2)/(b*q); D2=(y-x)**2/(b*q); X2=x**2/(b*q)
assert zero(O(W)+b*(u+XD+W)); assert zero(O(X2)-2*s*XD); assert zero(O(D2)-2*(q*XD*W-(s+1)*D2))
p1=O(phi); assert zero(p1+2*s*(u+W)); assert zero(p1+2*s*phi-2*s*(2*s-b)/b*W)
E=1-x**2*z/(b*q**2)
V0=(X2*(q*s+q+2)/(2*q*s)+2*(x*y/(b*q))/q+s*(y**2/(b*q))/q+s*(z/q)**2/b-(3*s+1)*(z/q)/b)/(s+1)
th=(s-1)*(2*s-b)/(b*(s+1)); a=(s-1)/(s+1)
assert zero(E-O(V0)-((1-th)*W**2+a*W*phi)); assert zero(E-O(V0)-(2*s*W**2-(s-1)*W*(1-X2))/(s+1)); print('(1),(2) ok')
om2=2*s*b*(s+1)/(s-b-1); c1=b*(s-b-1)/(2*s*(s+1)*d**2); c0=b*(b+3*b*s+2*s-2*s**2)/(4*s*(s+1)*d**2)
assert zero(E-c1*(om2*phi**2-p1**2)-O(V0+c0*phi**2)); print('(4) ok')
rH=s*(s+b+3)/(s-b-1); assert simplify(om2-b*(rH+s))==0; assert simplify(rH-1-(s+1)*(s+b+1)/(s-b-1))==0
# linearisation at E+ (x=y=e, e^2=bq, z=q)
e,l=symbols('e l'); J=Matrix([[-s,s,0],[1,-1,-e],[e,e,-b]]); cp=expand((l*eye(3)-J).det()).subs(e**2,b*q)
assert expand(cp-(l**3+(s+b+1)*l**2+b*(r+s)*l+2*s*b*q))==0
assert simplify(((s+b+1)*b*(r+s)-2*s*b*q)-b*((s+b+1-2*s)*r+(s+b+1)*s+2*s))==0 and simplify(((s+b+1)*b*(r+s)-2*s*b*q).subs(q,rH-1))==0
print('char poly, r_H, omega^2 ok;  r_H(10,8/3)=',rH.subs({s:10,b:Rational(8,3)}))
U=r/s*x**2+y**2+(z-2*r)**2; assert zero(O(U)-(-2*r*x**2-2*y**2-b*(z-2*r)**2-b*z**2+4*b*r**2)); print('absorbing ball ok (rate min(2s,2,b))')
# --- B : work in X,D,W derived above
X,D,w=symbols('X D W'); uu=X**2-1; ph=uu+2*s/b*w
L=lambda f: diff(f,X)*s*D+diff(f,D)*(q*X*w-(s+1)*D)-diff(f,w)*b*(uu+X*D+w)
mons=[(i,j,l_) for i in range(5) for j in range(5-i) for l_ in range(5-i-j) if (i+j)%2==0 and i+j+l_>0]; assert len(mons)==18
f1=expand(L(ph)); f2=expand(L(f1)); F=f2+k*f1+mu*ph
S=F**2+2*b*d*F*(P*w**2+R*D**2)+d**2*H*(q*w**2+b*D**2)*(q*w**2+D**2)
S2=(F+b*d*(P*w**2+R*D**2))**2+d**2*((q**2*H-b**2*P**2)*w**4+((b+1)*q*H-2*b**2*P*R)*w**2*D**2+b*(H-b*R**2)*D**4)
assert expand(S-S2)==0; print('(6) ok')
rhs=Poly(expand(b**2*(La*ph**2-Th*f1**2-S)),X,D,w).as_dict()
cols=[Poly(expand(L(X**i*D**j*w**l_)),X,D,w).as_dict() for i,j,l_ in mons]
rows=sorted(set(rhs).union(*cols)); K=QQ.frac_field(s,b,q)
M=DomainMatrix([[K.from_sympy(c.get(t,Integer(0))) for t in rows] for c in cols],(18,len(rows)),K)
N=M.nullspace().to_Matrix(); print('image monomials',len(rows),' rank',len(rows)-N.shape[0],' obstructions',N.shape[0])
obs=[]
for i in range(N.shape[0]):
    e_=sum(N[i,j]*rhs.get(t,0) for j,t in enumerate(rows)); n_=numer(together(e_)); 
    if expand(n_)!=0: obs.append(n_)
print('nontrivial obstructions',len(obs))
gens=(k,mu,H,P,R,La,Th)
KK=K; allm=sorted(set().union(*[Poly(o,*gens).as_dict() for o in obs]),reverse=True)
KE=K1=k-2*s
E1=12*q*s**3*d-b*q*d*H*(2*b**2+b*q+b*s+9*b+2*q*s+q-7*s+7)+2*b*s*P*(2*b*K1*(b-s+1)+mu*(b-4*s-2))+2*b*q*s*R*(4*(b-2*s)*(b-s+1)+3*(mu-2*s*K1))
E3=-q*d*H*(3*b*q-b*s+5*b+q*s-2*q+4*s+4)-2*s*P*(4*b*(s+1)*K1-mu*(3*b-2*s+4))+4*q*s*R*(3*b*K1-3*mu+2*(s+1)*(b-2*s))
EL=La-(mu**2+2*b**2*mu*P+b**2*q**2*H)
def rowsp(es,ms): return DomainMatrix([[K.from_sympy(Poly(e,*gens).as_dict().get(t,Integer(0))) for t in ms] for e in es],(len(es),len(ms)),K)
ms=sorted(set().union(*[Poly(expand(o),*gens).as_dict() for o in obs+[E1,E3,EL]]))
r0=rowsp(obs,ms).rank(); r1=rowsp(obs+[E1,E3,EL],ms).rank(); r2=rowsp([E1,E3,EL],ms).rank(); print('rank obs',r0,' with E1,E3,Lambda',r1,' alone',r2)
assert r0==r1 and r2==3
# Theta equation: eliminate Lambda from an obstruction containing Th; coefficient of Th
A=rowsp(obs,ms).rref()[0].to_Matrix()
o=[o for o in obs if Poly(o,*gens).as_expr().has(Th)][0]
pt=Poly(o.subs(La,mu**2+2*b**2*mu*P+b**2*q**2*H),Th); assert pt.degree()==1
print('coefficient of Theta:',factor(pt.coeff_monomial(Th)))
ThE=factor(-pt.coeff_monomial(1)/pt.coeff_monomial(Th)); print('Theta =',ThE)
open('theta.txt','w').write(str(ThE)+'\n')
# --- C : printed V, checked against original variables at Theta formula modulo E1,E3
names=dict(s=s,b=b,q=q,k=k,mu=mu,H=H,P=P,R=R,La=La,Th=Th,X=X,D=D,W=w); V=0
for li in open('../../../checks/V_coeffs.txt'):
    if li[0]!='#': m_,c_=li.split(' : '); c_=sympify(c_,names); V+=sympify(m_,names)*c_; dn=factor(denom(together(c_))); assert set(dn.free_symbols)<={s,b,q},dn
res=Poly(expand(La*ph**2-Th*f1**2-S-L(V)),X,D,w).as_dict(); res={t:v for t,v in res.items() if expand(v)!=0}; print('residual monomials of printed V',list(res))
so=solve([E1,E3],[H,P],dict=True)[0]; sub={La:La}
for t,v in res.items():
    v=v.subs(Th,ThE).subs(La,mu**2+2*b**2*mu*P+b**2*q**2*H)
    assert numer(together(v.subs(so))).expand()==0
print('printed V satisfies (5) whenever E1,E3,Lambda,Theta hold; its denominators contain only s,b,q')

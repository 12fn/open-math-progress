"""Referee r1. Identity (5), obstructions and Theta, from the ORIGINAL vector field, in x,y,z (not X,D,W); moment/elimination method.
V is an unknown combination of the 18 even nonconstant monomials x^i y^j z^k, i+j even, degree<=4. Nothing is read from the author's files."""
import pickle,sys
from sympy import *
from sympy.polys.matrices import DomainMatrix
s,b,q=symbols('s b q'); X,Y,Z=symbols('X Y Z'); k,mu,H,P,R,La,Th=G=symbols('k mu H P R La Th')
# scaling: x=e X, y=e Y, z=q Z, e^2=b q ; done here from the field itself
e,x,y,z=symbols('e x y z'); r=q+1
fx,fy,fz=s*(y-x),r*x-y-x*z,x*y-b*z; sb={x:e*X,y:e*Y,z:q*Z}
XX=expand(fx.subs(sb)/e); YY=expand(fy.subs(sb)/e); ZZ_=expand(expand(fz.subs(sb)/q).subs(e**2,b*q)); 
assert expand(XX-s*(Y-X))==0 and expand(YY-(r*X-Y-q*X*Z))==0 and expand(ZZ_-b*(X*Y-Z))==0
L=lambda f:expand(diff(f,X)*XX+diff(f,Y)*YY+diff(f,Z)*ZZ_)
u=X**2-1; W=1-Z; D=Y-X; d=2*s-b
phi=u+2*s/b*W; p1=L(phi); p2=L(p1); assert expand(p1+2*s*(u+W))==0
F=p2+k*p1+mu*phi; S=F**2+2*b*d*F*(P*W**2+R*D**2)+d**2*H*(q*W**2+b*D**2)*(q*W**2+D**2)
S6=(F+b*d*(P*W**2+R*D**2))**2+d**2*((q**2*H-b**2*P**2)*W**4+((b+1)*q*H-2*b**2*P*R)*W**2*D**2+b*(H-b*R**2)*D**4)
assert expand(S-S6)==0; print('(6) exact')
goal=Poly(expand(b**2*(La*phi**2-Th*p1**2-S)),X,Y,Z,*G)
mm=[(i,j,l) for i in range(5) for j in range(5) for l in range(5) if 0<i+j+l<=4 and (i+j)%2==0]; assert len(mm)==18
K=QQ.frac_field(s,b,q)
col={}; 
for n_,(i,j,l) in enumerate(mm): col[n_]={t:c for t,c in Poly(L(X**i*Y**j*Z**l),X,Y,Z).terms()}
mult=sorted({t[3:] for t in goal.as_dict()}); rhs={g:{} for g in mult}
for t,c in goal.as_dict().items(): rhs[t[3:]][t[:3]]=c
rows=sorted({t for c in col.values() for t in c}|{t[:3] for t in goal.as_dict()})
A=DomainMatrix([[K.from_sympy(sympify(col[n_].get(t,0))) for n_ in range(18)]+[K.from_sympy(sympify(rhs[g].get(t,0))) for g in mult] for t in rows],(len(rows),18+len(mult)),K)
Rr,piv=A.rref(); print('rows',len(rows),'rank of L on V-space',sum(p<18 for p in piv),'compatibility conditions',sum(p>=18 for p in piv))
assert [p for p in piv if p<18]==list(range(18))
Rm=Rr.to_Matrix(); gm=[prod(v**i for v,i in zip(G,g)) for g in mult]
obs=[sum(Rm[i,18+j]*gm[j] for j in range(len(mult))) for i in range(18,len(piv))]
# printed relations
K1=k-2*s; M=b+s+1
E1=12*q*s**3*d-b*q*d*H*(2*b**2+b*q+b*s+9*b+2*q*s+q-7*s+7)+2*b*s*P*(2*b*K1*(b-s+1)+mu*(b-4*s-2))+2*b*q*s*R*(4*(b-2*s)*(b-s+1)+3*(mu-2*s*K1))
E3=-q*d*H*(3*b*q-b*s+5*b+q*s-2*q+4*s+4)-2*s*P*(4*b*(s+1)*K1-mu*(3*b-2*s+4))+4*q*s*R*(3*b*K1-3*mu+2*(s+1)*(b-2*s))
EL=La-(mu**2+2*b**2*mu*P+b**2*q**2*H)
def ET(sg=1): return Th-(2*mu-k**2-2*b*s*q/M+sg*b**2*R*(mu+4*s*(s+1))*((s+1)*M+q*(b+1-s))/(2*s**2*(s+1)*M)
 +b*mu*P*((s+1)*M*(b*(2*s-1)+2*s*(s+1))-b*q*(b+1-s))/(2*q*s**2*(s+1)*M)
 +b*H*(q**2*b*(b-1)*(b+1-s)+q*(s+1)*(3*b**3+b**2*(3*s+8)+b*(2*s**2-s+5)+2*s*(s+1)**2)+2*b*(s+1)**2*M*(b+s+3))/(4*s**2*(s+1)*M))
def rank(es):
    ds=[Poly(together(e_).expand(),*G).as_dict() if False else Poly(expand(e_),*G,domain=K).as_dict() for e_ in es]; ks=sorted({t for d_ in ds for t in d_})
    return DomainMatrix([[K.from_sympy(sympify(d_.get(t,0))) for t in ks] for d_ in ds],(len(es),len(ks)),K).rank()
r_=[rank(obs),rank([E1,E3,EL,ET()]),rank(obs+[E1,E3,EL,ET()]),rank(obs+[E1,E3,EL,ET(-1)])]; print('ranks: obstructions %d, printed %d, together %d, with altered Theta %d'%tuple(r_))
assert r_[0]==r_[1]==r_[2]<r_[3]
den=set()
for i in range(18):
    for j in range(len(mult)):
        for f,_ in factor_list(denom(together(Rm[i,18+j])))[1]: den.add(f)
print('factors of denominators in V:',den)
# (4)
om2=2*s*b*(s+1)/(s-b-1); c1=b*(s-b-1)/(2*s*(s+1)*d**2); c0=b*(b+3*b*s+2*s-2*s**2)/(4*s*(s+1)*d**2)
V0=(X**2*(q*s+q+2)/(2*q*s)+2*X*Y/q+s*Y**2/q+s*Z**2/b-(3*s+1)*Z/b)/(s+1)
assert cancel(together(1-X**2*Z-c1*(om2*phi**2-p1**2)-L(V0+c0*phi**2)))==0; print('(4) exact, bound variable x^2 z = b q^2 X^2 Z')
l=symbols('l'); J=Matrix([XX,YY,ZZ_]).jacobian([X,Y,Z]).subs({X:1,Y:1,Z:1}); cp=Poly((l*eye(3)-J).det(),l); c3,c2,cc1,cc0=[factor(c) for c in cp.all_coeffs()]; print('char poly coefs',c3,c2,cc1,cc0,' Hurwitz:',factor(c2*cc1-cc0)); 
qH=(s+1)*(s+b+1)/(s-b-1); assert cancel((c2*cc1-cc0)-b*((s+1)*(s+b+1)-q*(s-b-1)))==0; assert cancel(om2-cc1.subs(q,qH))==0; assert cancel(s*(s+b+3)/(s-b-1)-1-qH)==0
print('E+- : Hurwitz determinant = b[(s+1)(s+b+1) - q(s-b-1)]: positive iff s<=b+1 or r<r_H; omega^2 exact')

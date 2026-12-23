"""Checks that the two equations printed in proof.md (E1, E3) are exactly the Theta-free residual equations."""
from sympy import *
import os,re
s,b,q,k,mu,H,P,R,La,Th=symbols('s b q k mu H P R La Th'); X,D,W=symbols('X D W')
N=dict(s=s,b=b,q=q,k=k,mu=mu,H=H,P=P,R=R,La=La,Th=Th,X=X,D=D,W=W); d=2*s-b; K=k-2*s
V=0
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'V_coeffs.txt')):
    if l[0]!='#': a,c=l.split(' : '); V+=sympify(a,N)*sympify(c,N)
u=X**2-1; phi=u+2*s/b*W; L=lambda f: diff(f,X)*s*D+diff(f,D)*(q*X*W-(s+1)*D)-diff(f,W)*b*(u+X*D+W)
p1=expand(L(phi)); F=expand(L(p1)+k*p1+mu*phi); S=F**2+2*d*b*F*(P*W**2+R*D**2)+H*d**2*(q*W**2+b*D**2)*(q*W**2+D**2)
C={m:e for m,e in Poly(expand(La*phi**2-Th*p1**2-S-L(V)),X,D,W).as_dict().items() if expand(e)!=0}
E1=12*q*s**3*d-b*q*d*H*(2*b**2+b*q+b*s+9*b+2*q*s+q-7*s+7)+2*b*s*P*(2*b*K*(b-s+1)+mu*(b-4*s-2))+2*b*q*s*R*(4*(b-2*s)*(b-s+1)+3*(mu-2*s*K))
E3=-q*d*H*(3*b*q-b*s+5*b+q*s-2*q+4*s+4)-2*s*P*(4*b*(s+1)*K-mu*(3*b-2*s+4))+4*q*s*R*(3*b*K-3*mu+2*(s+1)*(b-2*s))
free=[factor(e) for e in C.values() if not e.has(Th) and not e.has(La)]
assert len(C)==4 and len(free)==2
r=[[factor(e/E) for E in (E1,E3)] for e in free]; print(r if len(str(r))<400 else 'no simple ratio')
al,be=symbols('al be')
i3=[i for i in (0,1) if not r[i][1].has(H)]; assert len(i3)==1
e=free[1-i3[0]]
# the other equation is a combination c1*E1+c2*E3 with coefficients in Q(s,b,q)
A=[Poly(expand(t),k,mu,H,P,R).as_dict() for t in (e,E1,E3)]; ms=set().union(*A)
eq=[A[0].get(m,0)-al*A[1].get(m,0)-be*A[2].get(m,0) for m in ms]; so=solve(eq,(al,be),dict=True); assert len(so)==1
print('residual equation 1 =',factor(r[i3[0]][1]),'* E3'); print('residual equation 2 = (',factor(so[0][al]),') E1 + (',factor(so[0][be]),') E3'); assert so[0][al]!=0
# the printed formula for Theta: it solves the Theta equation modulo E1 = E3 = 0 (solve these for H, P and insert)
M=b+s+1
def Thf(sign=1): return (2*mu-k**2-2*b*s*q/M+sign*b**2*R*(mu+4*s*(s+1))*((s+1)*M+q*(b+1-s))/(2*s**2*(s+1)*M)
  +b*mu*P*((s+1)*M*(b*(2*s-1)+2*s*(s+1))-b*q*(b+1-s))/(2*q*s**2*(s+1)*M)
  +b*H*(q**2*b*(b-1)*(b+1-s)+q*(s+1)*(3*b**3+b**2*(3*s+8)+b*(2*s**2-s+5)+2*s*(s+1)**2)+2*b*(s+1)**2*M*(b+s+3))/(4*s**2*(s+1)*M))
La0=mu**2+2*b**2*mu*P+b**2*q**2*H
hla=[e for e in C.values() if e.has(La) and not e.has(Th)]; assert len(hla)==1 and expand(hla[0].subs(La,La0))==0
hth=[e for e in C.values() if e.has(Th)]; assert len(hth)==1
so=solve([E1,E3],(H,P),dict=True); assert len(so)==1
tst=lambda T: factor(together(hth[0].subs(Th,T).subs(La,La0).subs(so[0])))
assert tst(Thf())==0 and tst(Thf(-1))!=0
print('Lambda formula exact; Theta formula exact modulo E1, E3; altered Theta formula rejected')

"""Referee: build H,p,Theta,Lambda in Q(b,m,x) from (E1),(E3) and MY Theta (theta.txt from 01_derive.py), general multipliers."""
import os
from sympy import *
s,b,q,k,mu,H,P,R,La,Th,m,x,p=symbols('s b q k mu H P R La Th m x p')
d=2*s-b; K1=k-2*s
E1=12*q*s**3*d-b*q*d*H*(2*b**2+b*q+b*s+9*b+2*q*s+q-7*s+7)+2*b*s*P*(2*b*K1*(b-s+1)+mu*(b-4*s-2))+2*b*q*s*R*(4*(b-2*s)*(b-s+1)+3*(mu-2*s*K1))
E3=-q*d*H*(3*b*q-b*s+5*b+q*s-2*q+4*s+4)-2*s*P*(4*b*(s+1)*K1-mu*(3*b-2*s+4))+4*q*s*R*(3*b*K1-3*mu+2*(s+1)*(b-2*s))
ThE=sympify(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'theta.txt')).read(),dict(s=s,b=b,q=q,k=k,mu=mu,H=H,P=P,R=R,La=La))
SG=(b+1)*(1+m); NN=(b+1)*m; QH=(SG+1)*(SG+b+1)/NN; OM2=2*SG*b*(SG+1)/NN
def build(kap,mufac,Rex,theta_tamper=1):
    """kap may use s; returns dict of the 4 quantities as (sign, factor list) of num*den, plus rational functions"""
    e=[expand(cancel(t.subs(P,p*q)/q)) for t in (E1,E3)]
    base={q:QH*x,k:kap.subs(s,SG),mu:OM2*mufac,R:Rex,s:SG}
    row=[]
    for t in e:
        c=Poly(t,H,p); row.append([factor(together(c.coeff_monomial(v).subs(base,simultaneous=True))) for v in (H,p,1)])
    (a,b1,c1),(a2,b2,c2)=row; det=factor(a*b2-a2*b1); h=factor((b1*c2-b2*c1)/det); pp=factor((a2*c1-a*c2)/det)
    # verify solution
    for r_ in row: assert cancel(r_[0]*h+r_[1]*pp+r_[2])==0
    Lam=factor(together((mu**2+2*b**2*mu*p*q+b**2*q**2*H).subs(base,simultaneous=True).subs({H:h,p:pp})))
    The=factor(together(theta_tamper*ThE.subs(P,p*q).subs(base,simultaneous=True).subs({H:h,p:pp})))
    diffq=together(OM2*The-Lam); at1=cancel(diffq.subs(x,1))
    G=factor(diffq/(1-x)) if at1==0 else None
    out={'H':h,'H-b2p2':factor(h-b**2*pp**2),'H-bR2':factor(h-b*Rex**2),'G':G,'Theta':The,'Lam':Lam,'p':pp,'det':det,'gap':factor(diffq)}
    return out
caseI=(2*s*(x-1),(3-x)/2,-2*(b+1)*m/(b*(b+6))); caseII=(Integer(0),2-x,-2*(b+1)*m/(b*(b+6)))

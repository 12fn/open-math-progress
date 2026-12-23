"""Referee: a short printable equivalent of the Theta equation, modulo (E1),(E3) (which hold)."""
from polys import *
t1,t2=symbols('t1 t2'); e=Poly(expand((ThE+t1*E1+t2*E3)*4*q*s**3*(s+1)*(3*b+2*s+2)),k,mu,H,P,R)
eq=[e.coeff_monomial(k*P),e.coeff_monomial(k*R)]
so=solve(eq,(t1,t2),dict=True)[0]; print(so)
g=Poly(factor(cancel(together((ThE+so[t1]*E1+so[t2]*E3)))),k,mu,H,P,R)
short=sum(factor(c)*k**i*mu**j*H**l*P**n_*R**o for (i,j,l,n_,o),c in g.terms()); print('Theta =',short)
assert cancel(together(short-ThE-so[t1]*E1-so[t2]*E3))==0
M=b+s+1
hand=2*mu-k**2-2*b*q*s/M+b**2*R*(mu+4*s*(s+1))*((s+1)*M+q*(b+1-s))/(2*s**2*(s+1)*M) \
 +b*mu*P*((s+1)*M*(b*(2*s-1)+2*s*(s+1))-b*q*(b+1-s))/(2*q*s**2*(s+1)*M) \
 +b*H*(q**2*b*(b-1)*(b+1-s)+q*(s+1)*(3*b**3+b**2*(3*s+8)+b*(2*s**2-s+5)+2*s*(s+1)**2)+2*b*(s+1)**2*M*(b+s+3))/(4*s**2*(s+1)*M)
assert cancel(together(hand-short))==0; print('hand form verified')
assert cancel(together(hand*Rational(1001,1000)-short))!=0

"""Referee r2. H, p, Theta, Lambda and the four quantities of (7) as rational functions of (b,m,x), own code with fmpz_mpoly (python-flint).
Unknown H,p solved from the printed (E1),(E3) (verified in r1).  A rational function is (num,den) of fmpz_mpoly."""
import flint
from fractions import Fraction as Fr
ctx=flint.fmpz_mpoly_ctx.get(('b','m','x'),'lex'); b,m,x=ctx.gens(); one=ctx.from_dict({(0,0,0):1})
class Rf:
    __slots__='n','d'
    def __init__(S,n,d=None):
        if isinstance(n,Fr): d=one*n.denominator; n=one*n.numerator
        elif isinstance(n,int): n=one*n
        d=one if d is None else d
        g=n.gcd(d); 
        if g!=one: n,d=n//g,d//g          # exact divisions
        S.n,S.d=n,d
    def _c(S,o): return o if isinstance(o,Rf) else Rf(o)
    def __add__(S,o): o=S._c(o); return Rf(S.n*o.d+o.n*S.d,S.d*o.d)
    __radd__=__add__
    def __neg__(S): return Rf(-S.n,S.d)
    def __sub__(S,o): return S+(-S._c(o))
    def __rsub__(S,o): return S._c(o)+(-S)
    def __mul__(S,o): o=S._c(o); return Rf(S.n*o.n,S.d*o.d)
    __rmul__=__mul__
    def __truediv__(S,o): o=S._c(o); return Rf(S.n*o.d,S.d*o.n)
    def __rtruediv__(S,o): return S._c(o)/S
    def __pow__(S,k): return Rf(S.n**k,S.d**k)
    def at(S,B,Mm,Xx):
        v=lambda p: sum(Fr(int(c))*B**int(e[0])*Mm**int(e[1])*Xx**int(e[2]) for e,c in p.to_dict().items())
        return v(S.n)/v(S.d)
def relations(s,b,q,k,mu,R):
    """coefficients (H,p,1) of (E1)/q,(E3)/q with P=pq"""
    d=2*s-b; K=k-2*s
    e1=(-b*d*(2*b*b+b*q+b*s+9*b+2*q*s+q-7*s+7), 2*b*s*(2*b*K*(b-s+1)+mu*(b-4*s-2)), 12*s**3*d+2*b*s*R*(4*(b-2*s)*(b-s+1)+3*(mu-2*s*K)))
    e3=(-d*(3*b*q-b*s+5*b+q*s-2*q+4*s+4), -2*s*(4*b*(s+1)*K-mu*(3*b-2*s+4)), 4*s*R*(3*b*K-3*mu+2*(s+1)*(b-2*s)))
    return e1,e3
def solve(s,b,q,k,mu,R):
    (a1,b1,c1),(a2,b2,c2)=relations(s,b,q,k,mu,R); det=a1*b2-a2*b1; H=(b1*c2-b2*c1)/det; p=(a2*c1-a1*c2)/det; P=p*q; M=b+s+1
    La=mu*mu+2*b*b*mu*P+b*b*q*q*H
    Th=2*mu-k*k-2*b*s*q/M+b*b*R*(mu+4*s*(s+1))*((s+1)*M+q*(b+1-s))/(2*s*s*(s+1)*M) \
      +b*mu*p*((s+1)*M*(b*(2*s-1)+2*s*(s+1))-b*q*(b+1-s))/(2*s*s*(s+1)*M) \
      +b*H*(q*q*b*(b-1)*(b+1-s)+q*(s+1)*(3*b**3+b*b*(3*s+8)+b*(2*s*s-s+5)+2*s*(s+1)**2)+2*b*(s+1)**2*M*(b+s+3))/(4*s*s*(s+1)*M)
    return H,p,La,Th
def params(B,Mm,Xx,a,c,rho):
    s=(B+1)*(1+Mm); n=(B+1)*Mm; qH=(s+1)*(s+B+1)/n; q=Xx*qH; om2=2*s*B*(s+1)/n
    return s,q,-2*s*a*(1-Xx),om2*(1+c*(1-Xx)),rho*Mm/B,om2
def quantities(a,c,rho,theta_factor=1):
    B,Mm,Xx=Rf(b),Rf(m),Rf(x); s,q,k,mu,R,om2=params(B,Mm,Xx,a,c,rho(B)); H,p,La,Th=solve(s,B,q,k,mu,R)
    Th=Th*theta_factor; gap=om2*Th-La
    at1=sum(1 for _ in gap.n.compose(b,m,one).to_dict()); 
    return {'H':H,'H-b2p2':H-B*B*p*p,'H-bR2':H-B*R*R,'G':(gap/(1-Xx) if at1==0 else None)}
F=Fr
r0=lambda B:-2*(B+1)/(B+6)
r1=lambda B:-(F(38,100)+F(166,1000)*B)
# cell: (b lo, b hi or None),(m lo, m hi), a,c,rho : CLOSED ranges as printed in proof.md
cells={1:((F(1,10),None),(F(0),F(1)),F(1),F(1,2),r0),2:((F(1,5),None),(F(0),F(7,5)),F(1),F(1,2),r0),3:((F(1,3),F(40)),(F(0),F(2)),F(1),F(1,2),r0),
4:((F(1),F(4)),(F(0),F(12)),F(0),F(1),r0),5:((F(1,10),F(1,4)),(F(0),F(7,5)),F(1,2),F(1),r0),6:((F(1,10),F(3,20)),(F(7,5),F(15)),F(1,2),F(3),r1),
7:((F(3,20),F(1,3)),(F(7,5),F(15)),F(1,2),F(5,2),r1),8:((F(1,3),F(8,3)),(F(7,5),F(15)),F(0),F(2),r1),9:((F(8,3),F(8,3)),(F(0),F(169,11)),F(0),F(1),lambda B:Rf(F(-816,1000)) if isinstance(B,Rf) else F(-816,1000)),
10:((F(38),F(75)),(F(0),F(2)),F(-1,2),F(-3,4),lambda B:F(-5,2)*(B/B)),11:((F(70),F(190)),(F(0),F(2)),F(-1,2),F(-3,4),lambda B:-6*(B/B)),
12:((F(188),F(307)),(F(0),F(2)),F(-1,2),F(-3,4),lambda B:-10*(B/B)),13:((F(306),F(500)),(F(0),F(2)),F(-1,2),F(-3,4),lambda B:F(-29,2)*(B/B))}
if __name__=='__main__':
    import time
    for i in cells:
        t0=time.time(); br,mr,a,c,rho=cells[i]; Q=quantities(a,c,rho); 
        print('cell',i,'%.1fs'%(time.time()-t0))
        if i in (1,5,8,9,10):
          for kx,f in Q.items():
            for w,pol in (('num',f.n),('den',f.d)):
                con,fl=pol.factor(); print('  ',kx,w,con,[( (str(g) if len(g.to_dict())<8 else '%d terms deg %s; at m=0:%d terms, x=0:%d terms, m=x=0:%d'%(len(g.to_dict()),g.degrees(),len(g.compose(b,0*one,x).to_dict()),len(g.compose(b,m,0*one).to_dict()),len(g.compose(b,0*one,0*one).to_dict()))),int(e)) for g,e in fl])

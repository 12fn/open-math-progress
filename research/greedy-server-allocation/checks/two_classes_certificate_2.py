"""Second certificate for Theorem J (proof.md, section 12); shares no code or formula with two_classes_certificate_1.py.
L_c from the state sums as rational functions; the sign on [t0,T1] by Sturm root counting; the three pairs of step 1 from
double sums over states with integers. Needs the Python package sympy."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from sympy import Rational as Q, symbols, Poly, factorial, together, fraction, cancel
from math import comb
z=symbols('z')
qa,qb,t0,T1=Q(3169,1000),Q(1301,625),Q(3711,5000),Q(8056,10000); w=Q(6,5)
def mean(c,y):   # sum n p_n / sum p_n; p_n=y^n/n! below c, geometric from c on, r=y/c
    r=y/c; pc=y**c/factorial(c)
    num=sum(n*y**n/factorial(n) for n in range(c))+pc*(c/(1-r)+r/(1-r)**2)
    den=sum(y**n/factorial(n) for n in range(c))+pc/(1-r)
    return cancel(together(num/den))
m={ (n,c):mean(c,q*z) for n,q,cs in (('l',Q(1),(1,2)),('a',qa,(3,4)),('b',qb,(2,3))) for c in cs}
at=lambda k,x:m[k].subs(z,x)
nu=at(('a',3),t0)+w*at(('b',2),t0)
v1=nu-at(('a',4),1)-w*at(('b',3),1); v2=at(('a',3),T1)+w*at(('b',3),T1)-nu
gl=at(('l',1),t0)-at(('l',2),t0); v3=gl-(at(('b',2),t0)-at(('b',3),t0)); v4=gl-(at(('a',3),t0)-at(('a',4),t0))
for n,v in (("(N1)",v1),("(N2)",v2),("(N3), B-centre",v3),("(N3), A-centre",v4)): print(n,float(v)); assert v>0
assert [f"{float(v):.5f}" for v in (v1,v2,v3,v4)]==["0.00158","0.00305","0.00094","0.15087"],"the printed numbers"
assert 1-3/qa==Q(169,3169), "the limit of the loss"
g=m['b',2]-m['b',3]-m['a',3]+m['a',4]; n,d=fraction(cancel(together(g)))
n,d=Poly(n,z),Poly(d,z)
assert n.count_roots(t0,T1)==0 and d.count_roots(t0,T1)==0
assert g.subs(z,t0)>0 and g.subs(z,T1)>0
print("no root of numerator (degree",n.degree(),") or denominator (degree",d.degree(),") in [t0,T1]; values at ends",float(g.subs(z,t0)),float(g.subs(z,T1)))
low=min(float(g.subs(z,t0+(T1-t0)*Q(i,400))) for i in range(401)); print("least of 401 sample values",low); assert f"{low:.5f}"=="0.00053"
# order lemmas, integer weights: loads 15845:10408 (units of 1/5000); total(s) = sum over (n_A,n_B)
xa,xb=15845,10408; assert Q(xa,5000)==qa and Q(xb,5000)==qb
from fractions import Fraction
def wt(x,c,n):
    d=1
    for j in range(2,n+1): d*=min(j,c)
    return Fraction(x**n,d)
def tot(ca,cb,s): return sum(wt(xa,ca,i)*wt(xb,cb,s-i) for i in range(s+1))
for (wa,wb),(ra,rb) in (((1,3),(2,2)),((2,3),(3,2)),((4,1),(3,2))):
    lim=max(Fraction(xa,wa),Fraction(xb,wb)); prev=Fraction(1); s=0; strict=False
    while True:
        s+=1; r=tot(wa,wb,s)/tot(ra,rb,s); assert r>=prev; strict|=r>prev; prev=r
        if strict and tot(ra,rb,s+1)<=lim*tot(ra,rb,s): break
    print("order",(wa,wb),"over",(ra,rb),"monotone to s =",s,"then by the pole"); assert strict
print("CHECK PASSED")

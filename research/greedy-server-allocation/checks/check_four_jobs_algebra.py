"""Every formula and inequality of the proof of Theorem P for N = 4 (proof.md, section 15), symbolically; Lemma 6 (a) coefficient by
coefficient for k = 2 to 6 and s = 0 to 12 only (the proof on paper covers all k and s); the constants of Theorem Q (b).
Needs the Python package sympy."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from sympy import *
r,t=symbols('r t',positive=True); a=symbols('a1:5',positive=True); x=symbols('x1:5',positive=True)
R=Rational
f4={1:(1,1,1,1,1),2:(1,1,R(1,2),R(1,4),R(1,8)),3:(1,1,R(1,2),R(1,6),R(1,18)),4:(1,1,R(1,2),R(1,6),R(1,24))}
for c,v in f4.items():
    p=Integer(1)
    for n in range(1,5): p*=min(n,c); assert v[n]==1/p
g=symbols('g1:5',positive=True); G=(1,)+g           # convolution of the other centres, arbitrary
def F(c):
    f=[f4[c][n]*r**n for n in range(5)]
    return t*sum(f[n]*G[4-n] for n in range(5))-sum(f[n]*G[3-n] for n in range(4))
s,g2=g[0],g[1]
d=[r**2/2*(t*g2-s)+R(3,4)*r**3*(t*s-1)+R(7,8)*t*r**4, r**3/12*(t*s-1)+R(5,72)*t*r**4, t*r**4/72]
for k in range(3): assert expand(F(k+1)-F(k+2)-d[k])==0
# (i)
assert expand((d[1]-d[2])*12/r**3-(t*(s+r-r/3)-1))==0
H3=r**3/4+r**2*s/2+r*g2+g[2]; H4=r**4/8+r**3*s/4+r**2*g2/2+r*g[2]+g[3]
assert expand((s+2*r/3)*H3-H4-(r**4/24+r**3*s/3+r**2*(s**2/2+g2/6)+r*(s*g2-g[2]/3)+s*g[2]-g[3]))==0
# (ii)
G3=r**3+r**2*s+r*g2+g[2]; G4=r*G3+g[3]
for k,(q,m) in {1:(g2/2+r*s/6+5*r**2/36,s/2+2*r/3),2:(g2/2+r*s/4+r**2/9,s/2+3*r/4)}.items():
    e=expand((d[0]-d[k])/r**2).subs(t,G3/G4); assert simplify(e*G4-(G3*q-m*g[3]))==0
    assert Poly(expand((d[0]-d[k])/r**2),t).degree()==1 and all(cc>0 for cc in Poly(expand((d[0]-d[k])/r**2).coeff(t,1),r,*g).coeffs())
    P=Poly(expand(G3*q-m*g[3]),r); w=R(1,6) if k==1 else R(1,4)
    assert expand(P.coeff_monomial(1)-(g2*g[2]-s*g[3])/2)==0
    assert expand(P.coeff_monomial(r)-(w*s*g[2]+g2**2/2-(w+R(1,2))*g[3]))==0
    assert all(cc>0 for m2 in range(2,6) for cc in Poly(P.coeff_monomial(r**m2),*g).coeffs())
# Lemma 6 (a): coefficientwise, k<=6, s<=12
l=symbols('l'); cnt=0
for k in range(2,7):
    be=[Integer(1)]
    for n in range(1,15): be.append(be[-1]*min(n,k))
    for s_ in range(0,13):
        A=sum(l**m/be[m] for m in range(s_+1)); B=sum(l**(s_-m)/be[m] for m in range(s_+1))
        q,rem=div(Poly(expand(l**(s_+1)*B-A),l),Poly(l-1,l)); assert rem.is_zero
        assert all(cc>=0 for cc in (Poly(expand(be[s_+1]*A*B),l)-q).all_coeffs()); cnt+=1
# constants of Theorem Q (b)
y=symbols('y'); D=[]
for c in (1,2,3):
    E=lambda u: sum((u-k)*y**k/factorial(k) for k in range(u))
    gf=E(c+1).subs(y,c*y)/(c+1-c*y); L=diff(gf,y).subs(y,1)/gf.subs(y,1)      # mean number in M/M/(c+1), load c
    D.append(nsimplify(L-(c*diff(E(c),y)/E(c)).subs(y,c)))
print("D =",D,[N(z) for z in D]); assert D[0]==R(4,3) and D[1]==R(43,18) and abs(N(D[2])-3.41719)<1e-5
val=R(4,3)*(D[0]-D[1])*(D[2]-D[1]); print("pq cost",val,N(val)); assert val==-R(2071,1431) and D[2]==R(1630,477) and cnt==65
print("excluded y:",-val/2,N(-val/2)); assert -val/2==R(2071,2862)
print(cnt,"cases of Lemma 6 (a)"); print("CHECK PASSED")

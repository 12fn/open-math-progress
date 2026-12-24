# Symbolic checks (sympy) of the identities used in proof.md and of the note on printed formulas at its end.
# usage: python3 check_algebra.py
import sys
if not __debug__: sys.exit('refusing to run under -O')
if sys.argv[1:]: print('usage: python3 check_algebra.py',file=sys.stderr); sys.exit(64)
import sympy as sp
def zero(e,msg):
    assert sp.simplify(sp.together(sp.expand(e)))==0, msg
    print('ok',msg)
# Lemma 1 directly from g1=(1+ct)exp(-t): f''/(-e^{mt}H) = (m-psi')^2-psi''
t,c,q,m,z,d,p,s,k=sp.symbols('t c q m z d p s k',positive=True)
g=(1+c*t)*sp.exp(-t); H=(1-q*g)/(q+(1-2*q)*g)
r=1-c/(1+c*t); K=(1-2*q)/q**2; a=1/(1-q*g); b=1/(1+K*q*g)
S=lambda e: sp.simplify(sp.together(e.subs(sp.exp(-t),z)))
D=lambda e: sp.diff(e,t)
assert S(H-b/(q*a))==0 and S(D(r)-(1-r)**2)==0
assert S(D(a)+r*a*(a-1))==0 and S(D(b)+r*b*(b-1))==0
psi1=-D(H)/H; assert S(psi1+r*(a-b))==0
assert S(D(psi1)-(a-b)*(r**2*(a+b-1)-(1-r)**2))==0
f=sp.exp(m*t)*H; assert S(D(D(f))/f-((m-psi1)**2-D(psi1)))==0
print('ok Lemma 1, derivation of (1.1)')
# V' ~ B, using the flow on (rho,y,s): X=s^2, Q=y^2+rho^2
ro,y=sp.symbols('rho y',positive=True); X=s**2;Q=y**2+ro**2; R=1/(1+ro)
dro=-ro**2; dX=-R*X*Q; dQ=-R*(Q**2-1+X**2)/2; ds=dX/(2*s); dy=(dQ-2*ro*dro)/(2*y)
fl=lambda e: sp.diff(e,ro)*dro+sp.diff(e,y)*dy+sp.diff(e,s)*ds
A,Bb=sp.symbols('A B'); 
zero((-(A*(A-1))*1-(Bb*(Bb-1)))-(-(((A+Bb-1)**2-1+(A-Bb)**2)/2)),'Q-flow'); 
V=R*s*(y-s); C=1+4*ro**3+3*ro**4; RR=3*y**4-4*y**3*s+s**4; B=C-RR
zero(fl(V)/V/R*4*y*(y-s)-B,"sign of V' is B")
claim=-2*((y-s)**3*y**2*(3*y+s)-ro**2*(1+ro)**3*(1-3*ro))
# identity modulo B=0: B'/r - claim must be a multiple of B
num=sp.numer(sp.together(fl(B)/R-claim)); quo,rem=sp.div(sp.Poly(sp.expand(num),s),sp.Poly(sp.expand(B),s)); 
assert sp.simplify(rem.as_expr())==0; print("ok B'/r on B=0; quotient",sp.factor(quo.as_expr()))
zero(C-(1+ro)**2*(1-2*ro+3*ro**2),'C factors'); zero(RR-(y-s)**2*(3*y**2+2*y*s+s**2),'R factors')
b0=(1+ro**2)/2; zero((-2*R*b0*(b0-1)+2*ro**3)-C/(2*(1+ro)),'entry into V>0')
# two-patch reduction
g1,g2=sp.symbols('g1 g2'); dd=1-q
zero((1-q*g1)*(1-q*g2)-dd**2*g1*g2-((1-q*g1)-g2*(q+(1-2*q)*g1)),'(0.2)')
# Theorem 2
th,e,P,U=sp.symbols('theta e P U'); ph=sp.Symbol('phi')
zero((1+ph)**2*((ph/(1+ph))*(1-th)-e)-(1+ph)*(-(th-1+e)*ph-e),'phi flow')
# Theorem 3 expansion
a_=sp.symbols('a',positive=True)
ys=[sp.series(sp.exp((1+x)*t)/(1+t),t,0,4).removeO()-1 for x in (a_,-a_)]
E=sp.expand(d*(ys[0]+ys[1])+ys[0]*ys[1])
zero(E.coeff(t,1),'T3 linear'); zero(E.coeff(t,2)-(d*(1+a_**2)-a_**2),'T3 quadratic'); zero(E.coeff(t,3)+sp.Rational(2,3)*d,'T3 cubic')
# Theorem 4
kap=(1-2*p)/sp.sqrt(p*(1-p)); u=s*sp.sqrt((1-p)/p); l=-s*sp.sqrt(p/(1-p))
N_=sp.symbols('N',positive=True); sub=lambda e: sp.simplify(e.subs(p,1/(1+N_**2)))
assert sub(u-s*N_)==0 and sub(l+s/N_)==0 and sub(kap-(N_-1/N_))==0; print('ok u+l=kappa s, ul=-s^2 (p=1/(1+N^2))')
u,l,x=sp.symbols('u l x'); Y=lambda x: 1/(1+l)-(x-l)/(1+l)**2+(x-l)**2/((1+l)**2*(1+u))
zero(Y(u)-1/(1+u),'Y(u)'); zero(1/(1+x)-Y(x)-(x-l)**2*(u-x)/((1+x)*(1+l)**2*(1+u)),'interpolation')
w=sp.Symbol('w'); gg=(1-1/w)/q
zero(q*w**2*(gg*(1-t)-e)-((1-t-q*e)*w**2-(1-t)*w),'(3.1)')
Kc=t-1+e; W=1-(1+t)*e; et=q/(1-q)
zero(1-t-q*e-(1-q)*(1-t-et*Kc),'eta form'); zero(1-q*(1+t)*e-(1-q)*(1+et*W),'h')
zero(3*(Kc-(1+t/3)*W)-(e*(6+4*t+t**2)-(6-2*t)),'Pade form')
ee=sp.series(sp.exp(-t),t,0,6).removeO(); ratio=sp.series(sp.expand(t-1+ee)/sp.expand(1-(1+t)*ee),t,0,2).removeO(); zero(ratio-1-t/3,'K/W expansion')
j=sp.symbols('j'); assert all(sp.series((6-2*t)*sp.exp(t),t,0,12).removeO().coeff(t,i)==sp.Rational(6-2*i,sp.factorial(i)) for i in range(12)); print('ok coefficients')
# Proposition 2 / Theorem 5 expansion for one pair
Dl,Es=sp.symbols('D E',positive=True); cc=2-2*Es
rho=((1-Dl)*(2+cc*t)+sp.sqrt(((1-Dl)*cc*t)**2+4*Dl**2*(1+cc*t)))/2
h=sp.expand(sp.series(sp.log(rho)-t,t,0,4).removeO())
zero(sp.simplify(h.coeff(t,1)+Es),'pair linear'); zero(sp.simplify(h.coeff(t,2)-(1-Es)**2*(1-3*Dl)/(2*Dl)),'pair quadratic')
zero(sp.simplify(h.coeff(t,3).subs({Es:0,Dl:sp.Rational(1,3)})+sp.Rational(2,3)),'pair cubic')
# The number 9/32: a t^2 + b t^3 + c t^4 has a positive local maximum and minimum iff 9 b^2 > 32 a c (b<0<a,c); and kappa is the skewness of a 0-1 variable
aa,bb,ccc=sp.symbols('aa bb ccc'); zero(sp.discriminant(sp.expand(sp.diff(aa*t**2+bb*t**3+ccc*t**4,t)/t),t)-(9*bb**2-32*aa*ccc),'discriminant 9b^2-32ac')
mean=p; third=(1-p)*(0-mean)**3+p*(1-mean)**3; var=p*(1-p); zero(third**2/var**3-(1-2*p)**2/(p*(1-p)),'squared skewness of a 0-1 variable')
# Total population: with S diag(g) (Y,1-Y) = L (Y,1-Y) the factor of the total is L
Yy,Ll,D0=sp.symbols('Yy Ll D0'); e1=(1-D0)*g1*Yy+D0*g2*(1-Yy); e2=D0*g1*Yy+(1-D0)*g2*(1-Yy); zero(e1+e2-(Yy*g1+(1-Yy)*g2),'sum of the two rows = y g1+(1-y) g2')
# Printed formula (18) of the source = share of patch 1 in the dominant eigenvector for dispersal 1-d; the limit for d->1
G1,G2=sp.symbols('G1 G2',positive=True); y18=(-2*G2+d*G2+d*G1+sp.sqrt(d**2*G2**2-8*d*G1*G2+2*d**2*G1*G2+4*G1*G2+d**2*G1**2))/(2*(G1-G2))
zero(y18*(G1*y18+G2*(1-y18))-(d*G1*y18+(1-d)*G2*(1-y18)),'(18) is the fixed point of the map printed before it')
row1=lambda D: (1-D)*G1*y18+D*G2*(1-y18); row2=lambda D: D*G1*y18+(1-D)*G2*(1-y18)
zero(row1(1-d)*(1-y18)-row2(1-d)*y18,'(18) is the eigenvector for dispersal 1-d')
vals={G1:2,G2:sp.Rational(1,2),d:sp.Rational(3,10)}; assert sp.simplify((row1(d)*(1-y18)-row2(d)*y18).subs(vals))!=0 and 0<y18.subs(vals)<1; print('ok (18) is not the eigenvector for dispersal d')
chi=lambda D,z0: z0**2-(1-D)*(G1+G2)*z0+(1-2*D)*G1*G2         # characteristic polynomial of matrix (20); its larger root is lambda
zero(chi(sp.Rational(1,2),(G1+G2)/2),'lambda at d=1/2 is the mean of g1, g2 (the other root is 0)'); zero(chi(1,sp.sqrt(G1*G2)),'lambda at d=1 is sqrt(g1 g2)')
print('ALL OK')

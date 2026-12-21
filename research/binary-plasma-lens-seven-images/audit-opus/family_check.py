"""Independent checks of family.md with sympy/flint (nothing imported from check.py)."""
import sympy as sp, random
from sympy import Rational as R
import images_exact as I, cad_critical as cc
x,y,a,w,u,D,Al=sp.symbols('x y a w u D A')
Z0=lambda e: sp.expand(sp.together(e).as_numer_denom()[0])==0
dp=(x-a)**2+y**2+1; dm=(x+a)**2+y**2+1
X=x+w*(x-a)/dp+w*(x+a)/dm; Y=y+w*y/dp+w*y/dm
det=X.diff(x)*Y.diff(y)-X.diff(y)*Y.diff(x)
j=Al-1; L=u**2-4*j*(u-Al)
K=D**3+4*w*(w-1)*D**2+(8*w*u**2-4*w**2*(u**2+2*u+L))*D+16*w**2*u**3
xy={Al:a**2+1,u:x**2+y**2+a**2+1}
U=xy[u]; DD=sp.expand(dp*dm)
assert Z0(det-K.subs(D,DD).subs(u,U).subs(Al,a**2+1)/(dp*dm)**3); print('K identity OK')
g=u**2+2*w*(u-2*j); h=u**2-2*w*u+4*Al*w
Q=L**2+2*w*((3*u-2*Al-2*j)*L-4*(u-Al)*(u-2*j)**2)
assert Z0(K.subs(D,u**2)-u**2*g*h) and Z0(K.subs(D,L)-(L+2*w*u)*Q) and Z0(L-Al*u-(u-Al)*(u-4*j)); print('axis factorizations OK')
s=sp.symbols('s')
sepq=sp.Poly(sp.expand(sp.cancel(K.subs(D,Al*u)/(u*w**2)).subs(w,1/s)),s)
print('separator as quadratic in 1/w: leading coeff',sp.factor(sepq.LC()))
for s0 in (0,1/(3*Al)):
    p=sp.Poly(sp.expand(sepq.as_expr().subs(s,s0)),u); print('  1/w=',s0,'lead',sp.factor(p.LC()),'disc',sp.factor(sp.discriminant(p.as_expr(),u)))
# threshold bound: b*^2/w^2 = 16(p-A)^3/p^4 with p=A*sigma, sigma in (2,4]
sg=sp.symbols('sigma',positive=True)
ww=sp.simplify((Al*sg)**2/(2*Al*sg-4*Al))
b2=(Al*sg-Al)*(1+2*ww/(Al*sg))**2
print('b*^2/w^2 =',sp.factor(sp.simplify(b2/ww**2)),'; derivative',sp.factor(sp.diff(sp.simplify(b2/ww**2),sg)))
print('(j/w^2) derivative',sp.factor(sp.diff(sp.simplify(j/ww**2),sg)),'; total at w=4A:',sp.factor(sp.simplify((b2/ww**2+j/ww**2).subs(sg,4))))
# strip: my own septic from scratch, my own Bernstein conversion
Xs,Zs,v=sp.symbols('X Z v')
J=1-Xs/10; W=(39+Zs)/10; B=R(46,100)-R(5,100)*Zs; C=R(51105,10000)-R(525,100000)*Xs+R(87,1000)*Zs
r=v+2*W; Yv=r**2+C**2*v**2; E=(v-1)*r**2+4*J*(v+W)**2-(B**2+C**2)*v**2; M=4*J*v*(Yv+W**2*r)
P=sp.expand(M**2-(4*J+v)*M*E*r+4*J*Yv*E**2)
uu=sp.symbols('uu')
Qs=r**2*(uu**2-(4*J+v)*uu)+4*J*Yv; Ts=(uu-v)*(r*uu-4*J*W)**2-4*J*B**2*v**2*uu
assert sp.expand(r*Ts-(r*uu+4*J*v)*Qs-4*J*(E*r*uu-M))==0
assert sp.expand(E**2*Qs-P - (E*r*uu-M)*(sp.cancel((E**2*Qs-P)/(E*r*uu-M))))==0
print('strip elimination OK, deg P in v',sp.degree(P,v))
def bern_ok(p):
    p=sp.Poly(sp.expand(p),Xs,Zs); d,e=p.degree(Xs),p.degree(Zs)
    c={(k,l):sum(p.coeff_monomial(Xs**i*Zs**m)*sp.binomial(k,i)/sp.binomial(d,i)*sp.binomial(l,m)/sp.binomial(e,m) for i in range(k+1) for m in range(l+1)) for k in range(d+1) for l in range(e+1)}
    return min(c.values())>=0 and c[d,0]>0 and c[d,e]>0
cuts=[(sp.Integer(0),sp.Integer(1)),(Xs*(5-Xs),25-10*Xs)]+[(R(q),sp.Integer(1)) for q in('1/2','6/5','23/10','7/2','83/20','6')]
Pp=sp.Poly(P,v)
for i,(n,h_) in enumerate(cuts):
    val=sum(c*n**m[0]*h_**(8-m[0]) for m,c in Pp.terms())
    assert bern_ok((-1)**i*val),i
    if i: assert bern_ok(n*cuts[i-1][1]-cuts[i-1][0]*h_)
print('strip signs + - + - + - + - and cut order OK (independent Bernstein form)')
# random members of the strip through the unrelated (l,n) elimination
random.seed(7)
tests=[(9,R(0)),(9,R(999,1000))]+[(R(random.randint(900,20000),100),R(random.randint(0,999),1000)) for _ in range(6)]+[(10**6,R(1,2))]
for a2,Zv in tests:
    a2=R(a2); A_=a2+1; w_=A_*(39+Zv)/10; Xv=10/A_
    # source sqrt(A)(B,C): sqrt irrational -> pick rational source within 1e-12 (open condition)
    rt=sp.nsimplify(sp.N(sp.sqrt(A_),30),rational=True); ra=sp.nsimplify(sp.N(sp.sqrt(a2),30),rational=True)
    s_,_=I.exact(a2,w_,(rt*B.subs(Zs,Zv)/ra),rt*C.subs({Xs:Xv,Zs:Zv}),verbose=False)
    print('  a^2=%s Z=%s images %d all regular %s'%(a2,Zv,len(s_),all(not q[2].contains(0) for q in s_)))

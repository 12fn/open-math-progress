"""Referee: whole certificate at exact rational parameters.  Solve for V (18 unknowns) by linear algebra, not from V_coeffs.txt, build V1, and
check 1-X^2Z-L V1 = (c1/Theta)[S+(om2 Theta-Lambda)phi^2] exactly, plus all sign conditions. Also: Cramer determinant sign, Theta coefficient."""
from polys import *; import random, importlib
B2=importlib.import_module('02_bernstein'); from fractions import Fraction as F
X,D,w=symbols('X D W'); random.seed(11)
mons=[(i,j,l_) for i in range(5) for j in range(5-i) for l_ in range(5-i-j) if (i+j)%2==0 and i+j+l_>0]
rl=-(Rational(38,100)+Rational(166,1000)*b)*m/b; dr=-2*(b+1)*m/(b*(b+6))
def full(B_,S_,x_,a,c,Rex):
    B_,S_,x_=map(Rational,(B_,S_,x_)); M_=S_/(B_+1)-1; N_=S_-B_-1; QH_=(S_+1)*(S_+B_+1)/N_; Qv=QH_*x_; o=2*S_*B_*(S_+1)/N_
    kv=2*S_*a*(x_-1); mv=o*(1+c*(1-x_)); Rv=Rex.subs({b:B_,m:M_}); par={s:S_,b:B_,q:Qv,k:kv,mu:mv,R:Rv}
    so=solve([E1.subs(par),E3.subs(par)],[H,P],dict=True)[0]; Hv,Pv=so[H],so[P]; La_=mv**2+2*B_**2*mv*Pv+B_**2*Qv**2*Hv; Tv=ThE.subs(par).subs({H:Hv,P:Pv})
    dd=2*S_-B_; u=X**2-1; ph=u+2*S_/B_*w; L=lambda f:diff(f,X)*S_*D+diff(f,D)*(Qv*X*w-(S_+1)*D)-diff(f,w)*B_*(u+X*D+w)
    p1=expand(L(ph)); p2=expand(L(p1)); Fv=p2+kv*p1+mv*ph; Sv=Fv**2+2*B_*dd*Fv*(Pv*w**2+Rv*D**2)+dd**2*Hv*(Qv*w**2+B_*D**2)*(Qv*w**2+D**2)
    cs=symbols('v0:18'); V=sum(c_*X**i*D**j*w**l_ for c_,(i,j,l_) in zip(cs,mons))
    sol=solve(Poly(expand(La_*ph**2-Tv*p1**2-Sv-L(V)),X,D,w).coeffs(),cs,dict=True); assert len(sol)==1; V=V.subs(sol[0]); assert not V.free_symbols-{X,D,w}
    c1=B_*(S_-B_-1)/(2*S_*(S_+1)*dd**2); c0=B_*(B_+3*B_*S_+2*S_-2*S_**2)/(4*S_*(S_+1)*dd**2); Y,Z=X+D,1-w
    V0=(X**2*(Qv*S_+Qv+2)/(2*Qv*S_)+2*X*Y/Qv+S_*Y**2/Qv+S_*Z**2/B_-(3*S_+1)*Z/B_)/(S_+1)
    V1=V0+c0*ph**2+c1/Tv*V
    lhs=expand(1-X**2*Z-L(V1)); assert expand(lhs-c1/Tv*(Sv+(o*Tv-La_)*ph**2))==0
    ok=Hv>0 and Qv**2*Hv>B_**2*Pv**2 and Hv>B_*Rv**2 and o*Tv>=La_>0 and (x_<1 or o*Tv==La_); assert ok
    return True
h=Rational(1,2); n=0
for B_,S_,cs in [('1/10','11/5',(1,h,dr)),('1/10','111/100',(1,h,dr)),('1000','2002',(1,h,dr)),('1000','1001.001',(1,h,dr)),('1/5','2.88',(1,h,dr)),('1/3','4',(1,h,dr)),('40','123',(1,h,dr)),('8/3','10',(0,1,dr)),('1','26',(0,1,dr)),('4','65',(0,1,dr)),('8/3','143/3',(0,1,dr)),
   ('1/10','2.64',(h,1,dr)),('1/10','17.6',(h,3,rl)),('1/4','20',(h,Rational(5,2),rl)),('8/3','176/3',(0,2,rl)),('1/3','64/3',(0,2,rl)),('8/3','60',(0,1,-Rational(816,1000)*m/b))]:
    for x_ in ('1','999/1000','1/2','1/1000000'): n+=full(B_,S_,x_,*cs)
print('full certificate exact at',n,'parameter points, including x=1 and x=1e-6')
f=F; U=lambda a,c:('aff',f(a),f(c))
for nme,cs,mp in (('I',build(*caseI),[(('inv',f(1,10)*f(99,100)),U(0,1)),(('inv',f(1,5)*f(99,100)),U(0,f(7,5))),(U(f(33,100),40),U(0,2))]),('II',build(*caseII),[(U(f(99,100),4),U(0,12))])):
    for bb,mm in mp:
        for sg in (1,-1):
            r=B2.positive(sg*cs['det'],(bb,mm,U(0,1)))
            if r[0]: print('case',nme,'Cramer determinant has constant sign',sg); break
        else: print('case',nme,'determinant sign not shown',r)

from core import *
from math import comb
import sympy as sp, numpy as np, collections
# --- A. bracket at mu=1/4
m=Fr(1,4); lo,hi=Fr(77487606,10**8),Fr(77487608,10**8)
for e in(lo,hi): print('A eps',float(e),'axis',axis(m,e*3/2),'K',K(m,e*3/2),'total',count(m,e*3/2),'q a^2>3/5',e*3/2*Fr(9,16)>Fr(3,5))
def P(d,q):
    return [d**3*q,4*d**3*q,d*(6*d*d*q-1),4*d*(d*d*q-1),q*(d**3+(1-d)**3)-6*d,3-6*d,9-6*d,10-4*d,5-d,Fr(1)]
# independent build of P from E-free definition is in sym.py; check b certificate
b=Fr(36160559,10**8); print('A P(b) at lo',float(ev(P(m,lo*3/2),b)),ev(P(m,lo*3/2),b)<Fr(-85,10**11))
p=P(m,hi*3/2)
A1=[sum(p[j]*b**j*comb(9-j,i-j) for j in range(i+1)) for i in range(10)]
A2=[sum(p[j]*b**(j-i)*comb(j,i) for j in range(i,10)) for i in range(10)]
print('A min coef hi',float(min(A1)),float(min(A2)))
R,u=curves(m)[2]; print('A eps*',mp.nstr(R*2/3,20),'u*',mp.nstr(u,20),0.3616055903<u<0.3616055904)
print('A even eps at mu=1/4:',[(n,mp.nstr(c[0]*2/3,15),{'I':6,'L':4,'R':2}[n]+2*K(m,c[0])) for n,c in zip('ILR',curves(m))])
# --- B. discriminants: all q in (0,3/2] with any repeated axial root in the open interval
q,x=sp.symbols('q x'); mism=0
for m in [Fr(1,50),Fr(1,10),Fr(1,5),Fr(1,4),Fr(1,3),Fr(2,5),Fr(9,20),Fr(49,100)]:
    a=1-m;S=lambda f:sp.Rational(f.numerator,f.denominator); M_,a_=S(m),S(a); found=[]
    for sa,sm,l,h_ in((-1,-1,None,-m),(1,-1,-m,a),(1,1,a,None)):
        A,B=x+M_,x-a_
        pol=sp.Poly(sp.expand(x*A**4*B**4-a_*sa*A**2*B**4+q*a_**3*sa*B**4-M_*sm*B**2*A**4+q*M_**3*sm*A**4),x)
        D=sp.Poly(sp.discriminant(pol),q)
        for r in D.sqf_part().real_roots():
            r=sp.N(r,40)
            if 0<r<=sp.Rational(3,2):
                cof=[mp.mpf(str(sp.N(c.subs(q,r),45))) for c in pol.all_coeffs()]
                rts=mp.polyroots(cof,maxsteps=2000,extraprec=400)
                rr=sorted(z.real for z in rts if abs(z.imag)<1e-14 and (l is None or z.real>l) and (h_ is None or z.real<h_) )
                if any(abs(s-t)<1e-13 for s,t in zip(rr,rr[1:])): found.append(mp.mpf(str(r)))
    cs=[c[0] for c in curves(m) if c[0]<=1.5]; good=len(found)==len(cs) and all(abs(f-g)<1e-20 for f,g in zip(sorted(found),cs)); mism+=not good
    print('B',m,good,[mp.nstr(f*2/3,12) for f in sorted(found)])
# --- C. brute 2D multistart Newton, no distance reduction
def brute(m,q,ng=90):
    m,q=float(m),float(q);a=1-m
    g=np.linspace(-2.2,2.2,2*ng); X,Y=np.meshgrid(g+1e-4,np.linspace(0.0,1.6,ng)); 
    ax=np.concatenate([-m-np.geomspace(1e-3,2,500),-m+np.geomspace(1e-3,.999,500),a-np.geomspace(1e-3,.999,500),a+np.geomspace(1e-3,2,500)])
    rng=np.random.default_rng(1); th=rng.uniform(0,np.pi,6000); rr=np.exp(rng.uniform(np.log(m*.1),0.7,6000)); 
    X=np.concatenate([X.ravel(),ax,a+rr*np.cos(th)]);Y=np.concatenate([Y.ravel(),0*ax,rr*np.sin(th)])
    def F(X,Y,jac=True):
        gx,gy=X.copy(),Y.copy();xx=np.ones_like(X);yy=np.ones_like(X);xy=np.zeros_like(X)
        for M,Pp in((a,-m),(m,a)):
            dx=X-Pp;r2=dx*dx+Y*Y;r=np.sqrt(r2);w=M/r**3-q*M**3/r**5;wr=-3*M/r**5+5*q*M**3/r**7
            gx-=w*dx;gy-=w*Y;xx-=w+wr*dx*dx;yy-=w+wr*Y*Y;xy-=wr*dx*Y
        return gx,gy,xx,yy,xy
    with np.errstate(all='ignore'):
        for _ in range(80):
            gx,gy,xx,yy,xy=F(X,Y);D=xx*yy-xy*xy;sx=(gx*yy-gy*xy)/D;sy=(gy*xx-gx*xy)/D
            n=np.hypot(sx,sy);dm=np.minimum(np.hypot(X+m,Y),np.hypot(X-a,Y));k=np.minimum(1,.3*dm/n);X=X-k*sx;Y=Y-k*sy
        gx,gy,*_=F(X,Y);g_=np.isfinite(X)&(np.hypot(gx,gy)<1e-9)&(np.hypot(sx,sy)<1e-10)
    pts=set()
    for X0,Y0 in zip(X[g_],np.abs(Y[g_])):pts.add((round(X0,6),round(Y0,6)))
    pts=sorted(pts);out=[]
    for pp in pts:
        if all(np.hypot(pp[0]-o[0],pp[1]-o[1])>1e-5 for o in out):out.append(pp)
    on=sum(o[1]<1e-6 for o in out);return on,len(out)-on
import random;random.seed(7);bad=tot=0;hist=collections.Counter()
for _ in range(160):
    m=Fr(random.randint(3,50),100);qq=Fr(random.randint(2,150),100)
    if random.random()<.5: qq=Fr(random.randint(1,70),100)
    b2=brute(m,qq);e=(sum(axis(m,qq)),K(m,qq));tot+=1;hist[e[0]+2*e[1]]+=1
    if b2!=e:bad+=1;print('C mismatch',m,qq,b2,e)
print('C tested',tot,'mismatch',bad,dict(hist))
# --- D. totals along each branch, fine scan, and the R=Q point
prev=None
for i in range(5,500):
    m=Fr(i,1000);cs=curves(m);t=tuple((ax+2*K(m,c[0])) if c[0]<=1.5 else None for ax,c in zip((6,4,2),cs))
    if t!=prev:print('D from mu',float(m),'totals I,L,R',t);prev=t
f=lambda mm:gmax(lambda u:E(mm,u),mp.mpf(0),mp.mpf(1))[0]-H/(1-mm)**2
l,r=mp.mpf('.3'),mp.mpf('.5')
for _ in range(90):
    k=(l+r)/2
    if f(k)>0:l=k
    else:r=k
QQ=H/(1-l)**2;rm=radii(QQ*l*l);print('D R=Q at mu',mp.nstr(l,20),'eps',mp.nstr(QQ*2/3,15),'c+s_-',mp.nstr(c+rm[0],10),'K',sum(c+s>1 for s in rm),'total',2+2*sum(c+s>1 for s in rm))
g=lambda mm:gmax(lambda u:E(mm,u),mp.mpf(0),mp.mpf(1))[0]-mp.mpf(3)/2
l,r=mp.mpf('.02'),mp.mpf('.3')
for _ in range(90):
    k=(l+r)/2
    if g(k)>0:l=k
    else:r=k
print('D R curve enters eps<=1 at mu',mp.nstr(l,12))

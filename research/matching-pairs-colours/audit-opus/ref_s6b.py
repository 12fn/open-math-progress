"""Referee's own certificate for 0<eps<=E0, 0.49<=c<=4.  Automatic Taylor (jets) in eps with a ball remainder; no hand expansion for t<=6.
F(eps,t)=y_k/eps at k=t/eps:  F = c q e^{-t g}[ (1+a) exp(-t w Lam(eps w)) - (1+q bk) e^{-t g} e^{-t^2 L} ],
g=ln(1+c eps)/eps, L=Lam(eps^2), Lam(z)=-ln(1-z)/z, bk=exp(-t eps L), w=q(1-bk)/eps = q t L E1(t eps L), a=1-eps w, E1(z)=(1-e^{-z})/z."""
import sys, random
from flint import arb,ctx
ctx.prec=64
E0=arb(sys.argv[1]); nc=int(sys.argv[2]); nk=int(sys.argv[3]); T=6
hull=lambda a,b: arb(a).union(arb(b))
U=lambda z:arb(z.upper()); Lo=lambda z:arb(z.lower()); aU=lambda z:U(abs(z))
# jets: lists of 3 Taylor coefficients
def mul(a,b): return [a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[1]*b[1]+a[2]*b[0]]
def add(a,b): return [x+y for x,y in zip(a,b)]
def sc(k,a): return [k*x for x in a]
def comp(f,z): return [f[0],f[1]*z[1],f[1]*z[2]+f[2]*z[1]*z[1]]    # f = Taylor coefs of outer fn at z[0]
def ex(z): e=z[0].exp(); return comp([e,e,e/2],z)
def Lam(z):   # int_0^1 du/(1-zu): coef j in [min,max] of (1-z u)^{-(j+1)} /(j+1), u in[0,1]
    v=hull(1,1/(1-z)); return [v,v**2/2,v**3/3]
def Ei(z): v=hull(1,(-z).exp()); return [v,-v/2,v/6]
def gj(c,e): v=hull(1,1/(1+c*e)); return [c*v,-c**2*v**2/2,c**3*v**3/3]
def F(c,t,e):
    E=[e,arb(1),arb(0)]; one=[arb(1),arb(0),arb(0)]
    v=1/(1+c*e); q=[v,-c*v*v,c*c*v**3]
    L=comp(Lam(e*e),[e*e,2*e,arb(1)]); g=gj(c,e)
    z=sc(t,mul(E,L)); bk=ex(sc(-1,z)); w=sc(t,mul(q,mul(L,comp(Ei(z[0]),z))))
    ew=mul(E,w); a=add(one,sc(-1,ew)); eg=ex(sc(-t,g))
    A=mul(add(one,a),ex(sc(-t,mul(w,comp(Lam(ew[0]),ew)))))
    B=mul(mul(add(one,mul(q,bk)),eg),ex(sc(-t*t,L)))
    return sc(c,mul(mul(q,eg),add(A,sc(-1,B))))
# self-tests against direct term
random.seed(1)
def direct(c,k,e):
    s=c*e; q=1/(1+s); x=s*q; b=1-e*e; bk=b**k; u=q*bk; a=x+u; return x*q**k*((1+a)*a**k-(1+u)*u**k)/e
for _ in range(300):
    c=arb(random.uniform(.49,4)); k=random.randint(0,600); e=arb(random.uniform(1e-3,.01)); t=k*e
    assert t<=6.1; f=F(c,t,e)[0]; assert f.overlaps(direct(c,k,e))
    z=F(c,t,arb(0)); e1=(-c*t-t*t).exp(); e2=(-2*c*t-t*t).exp()
    R=2*c*(e1*(c*c*t/2-c+c*t*t-t/2)-e2*(c*c*t-c-(t+c)/2)); assert z[0].overlaps(2*c*(e1-e2)) and z[1].overlaps(R)
    full=F(c,t,hull(0,e)); d=direct(c,k,e); assert (z[0]+e*z[1]+e*e*full[2]).overlaps(d)
print("self-tests ok: jets give G and the exact first-order term")
J0=lambda a:arb.pi().sqrt()/2*(a*a/4).exp()*(a/2).erfc()
J=lambda a:hull(J0(Lo(a)),J0(U(a)))   # J decreasing
# cross-check J by monotone lower/upper sums
for a in (arb(1),arb(3)):
    n=4000; h=arb(8)/n; s=sum(((-a*h*i-(h*i)**2).exp() for i in range(n)),arb(0))*h; assert J(a)<s+1e-12 and J(a)>s-h
def mom(a,M):
    m=[J(a)]; m.append((1-a*m[0])/2)
    for i in range(2,M+1): m.append(((i-1)*m[i-2]-a*m[i-1])/2)
    return m
Yt=lambda c:2*c*(J(c)-J(2*c)); ell=lambda c:1-1/(1+c*c)-Yt(c); LS=Lo(ell(arb('1.56223944')))
def intR(c):
    m=mom(c,2); n=mom(2*c,1)
    return 2*c*((c*c/2-arb(1)/2)*m[1]-c*m[0]+c*m[2]-((c*c-arb(1)/2)*n[1]-arb(3)/2*c*n[0]))
def poly(p,t):
    r=arb(0)
    for x in reversed(p): r=r*t+x
    return r
def dp(p): return [i*p[i] for i in range(1,len(p))]
worst=None; dt=arb(T)/nk; ebox=hull(0,E0); wc=arb('3.51')/nc
for i in range(nc):
    c=hull(arb('0.49')+wc*i,arb('0.49')+wc*(i+1)); mid=arb((arb('0.49')+wc*i+wc/2).mid())
    C=arb(0)
    P1=[-c,c*c/2-arb(1)/2,c]; P2=[-arb(3)/2*c,c*c-arb(1)/2]
    for j in range(nk):
        t=hull(dt*j,dt*(j+1)); K=F(c,t,ebox)[2]
        neg=U(-K); neg=neg if neg>0 else arb(0)
        e1=(-c*t-t*t).exp(); e2=(-2*c*t-t*t).exp(); d1,d2=c+2*t,2*c+2*t
        G2=2*c*(e1*(d1*d1-2)-e2*(d2*d2-2)); Rp=2*c*(e1*(poly(dp(P1),t)-d1*poly(P1,t))-e2*(poly(dp(P2),t)-d2*poly(P2,t)))
        C+=dt*(aU(G2)/8+aU(Rp)/2)+(dt+E0)*neg
    Ir=Lo(intR(c)) # ball of width wc, fine for nc>=1000
    room=LS-(1-1/(1+(U(c))**2)-Yt(Lo(c))); room=Lo(room); cr=room/E0 if room>0 else arb(0)
    m=Lo(Ir-E0*C+cr-arb(10)**-8)
    if worst is None or m<worst[0]: worst=(m,c)
    if i%(nc//12)==0: print(mid.str(5,radius=False),"intR",Ir.str(5,radius=False),"C",U(C).str(5,radius=False),"credit",cr.str(4,radius=False),"margin",m.str(5,radius=False),flush=True)
print("WORST",worst[0].str(6,radius=False),worst[1].str(5),"CERTIFIED" if worst[0]>0 else "FAILED",sys.argv)

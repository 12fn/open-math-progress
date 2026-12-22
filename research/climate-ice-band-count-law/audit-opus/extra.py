"""Mean temperature, sea edge, odd-branch equator formula, pair-map orders: all by direct integration."""
from hp import *
mod=Mod(); Tps,Qs=qstar(mod,-39.0158,297.3912); c=mod.c; k=consts(mod,Tps,Qs)
S0=lambda x:mod.s0*x-mod.s2*x**3/3
def edges(x,y,v,s,n,Q):
    e=[]
    for i in range(n):
        a=mod.ser(x,y,v,mod.fl if s>0 else mod.fi,Q,M=30); a[0]-=mod.hl
        t=(-a[1]-s*sqrt(a[1]**2-4*a[2]*a[0]))/(2*a[2])
        for _ in range(9): u,w=ev(a,t); t-=u/w
        x,y,v,s=x+t,mod.hl,w,-s; e.append(x)
    return e
r0=ocean(mod,Tps,Qs,c)[0]
sea=lambda r:Qs*(mod.fs*(S0(r)-S0(c))+mod.fi*(S0(1)-S0(r)))
# land at -1: absorbed = 203-B+flux balance -> mean = c*(-1)+ocean integral; ocean integral=(sea-203(1-c)-Phi)/B, Phi=0 at limit
mref=-c+(sea(r0)-mod.A*(1-c))/mod.B
for m in (20,40,80,81):
    for s in (1,-1):
        A=k['Ap'] if s>0 else k['Am']
        F=lambda z:(lambda o,l:[l[0]-o[1],(l[1]-o[2])/m])(ocean(mod,z[1],Qs,c),land(mod,mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,m,Qs,c))
        z=newton(F,[A,Tps]); r=ocean(mod,z[1],Qs,c)[0]
        e=[mpf(0)]+edges(mpf(0),mod.hl+s*z[0]/m**2,mpf(0),s,m,Qs)+[c]
        tot=sum(Qs*(mod.fl if s*(-1)**i>0 else mod.fi)*(S0(e[i+1])-S0(e[i])) for i in range(m+1))+sea(r)
        mean=(tot-mod.A)/mod.B
        print('m',m,'start',s,'final',s*(-1)**m,'m^2(mean-ref)',mp.nstr(m*m*(mean-mref),9),'m^2(r-r*)',mp.nstr(m*m*(r-r0),8))
# physical ripple size and stripe width
print('stripe width deg ~',22.5,'/m')
# order of the two-turn map (1): z'=z+2k+O(k^3), k'=k+O(k^4), measured from ODE at x0=0.2
Q=Qs
S=lambda x:mod.s0-mod.s2*x*x
bp=lambda x:mod.fl*Q*S(x)-mod.A+mod.B; bm=lambda x:mod.A-mod.B-mod.fi*Q*S(x)
a=lambda x:mod.D*(1-x*x); d=lambda x:cbrt(a(x)/(1/bp(x)+1/bm(x)))
# homogeneous even E at x by series
def E(x):
    y=mpf(1);t=mpf(0); g0=mod.A; 
    s=[mpf(1),mpf(0)]; b=mod.B/mod.D
    for n in range(120): s.append((n*(n+1)+b)*s[n]/((n+1)*(n+2)))
    return ev(s,x)
def turn_k(x0,h,sg):  # state u_t=0 at x0: y=sg*h*E, y'=sg*h*E'; k from height formula
    e,de=E(x0); b=bp(x0) if sg>0 else bm(x0)
    # |u|=k^2/(2 F H^(2/3)), F=aE^3 b, H=T/(aE^3)
    F=a(x0)*e**3*b; HH=(1/bp(x0)+1/bm(x0))/(a(x0)*e**3)
    return sqrt(2*h*F*HH**(mpf(2)/3)),e,de
def step(x0,h,sg):
    e,de=E(x0); aa=mod.ser(x0,mod.hl+sg*h*e,sg*h*de,mod.fl if sg>0 else mod.fi,Q,M=30); aa[0]-=mod.hl
    t=sqrt(-aa[0]/aa[2])
    for _ in range(12): u,w=ev(aa,t); t-=u/w
    x1=x0+t; bb=mod.ser(x1,mod.hl,w,mod.fl if sg<0 else mod.fi,Q,M=30); bb[0]-=mod.hl
    t2=t*(bp(x0)/bm(x0) if sg>0 else bm(x0)/bp(x0))
    f=lambda t:(lambda p,q:p[1]*q[0]-p[0]*q[1])(ev(bb,t),E(x1+t))   # zero of (y/E)'
    t2=findroot(f,(t2,t2*mpf('1.001')),tol=mpf(10)**-60); 
    return x1+t2,abs(ev(bb,t2)[0])/E(x1+t2)[0],-sg
zint=lambda p,q:quad(lambda x:d(x)**2/a(x),[p,q])
for sg in (1,-1):
    prev=None
    for j in range(5,11):
        h=mpf(4)**-j*mpf('.1'); x0=mpf('.2'); k0=turn_k(x0,h,sg)[0]
        x1,h1,s1=step(x0,h,sg); x2,h2,s2=step(x1,h1,s1); k1=turn_k(x1,h1,s1)[0]; k2=turn_k(x2,h2,s2)[0]
        cur=(abs(k1-k0),abs(zint(x0,x2)-2*k0),abs(k2-k0),abs(zint(x0,x1)-k0))
        if prev: print('sign',sg,'k0',mp.nstr(k0,4),'orders: dk one step, dz-2k pair, dk pair, dz-k one step:',[mp.nstr(mp.log(p/q,2),5) for p,q in zip(prev,cur)])
        prev=cur

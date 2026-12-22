"""Independent high-precision check (mpmath), from the ODE in x=sin(latitude) by Taylor stepping. No author code or formula used in part A/B."""
import sys
from mpmath import mp, mpf, sin, cos, pi, findroot, sqrt, quad, cbrt, diff, matrix, lu_solve
mp.dps=34
M=44
class Mod:
    def __init__(s,B='2.09',rat='.208',A='203',s0='1.239',s2='.716',fi='.4',fl='.7',fs='.94',hl='-1',hs='-10',half=None):
        s.B,s.rat,s.A,s.s0,s.s2,s.fi,s.fl,s.fs,s.hl,s.hs=[mpf(v) for v in (B,rat,A,s0,s2,fi,fl,fs,hl,hs)]
        s.D=s.rat*s.B; s.ang=pi/8 if half is None else mpf(half); s.c=sin(s.ang)
    def g(s,x,f,Q): return [(Q*f*(s.s0-s.s2*x*x)-s.A)/s.D,-2*Q*f*s.s2*x/s.D,-Q*f*s.s2/s.D]
    def ser(s,x,y,v,f,Q,M=M):
        g=s.g(x,f,Q)+[0]*M; q=1-x*x; b=s.B/s.D; a=[y,v]
        for n in range(M-2): a.append((2*x*(n+1)**2*a[n+1]+(n*(n+1)+b)*a[n]-g[n])/(q*(n+1)*(n+2)))
        return a
    def pole(s,T,f,Q,d):   # value, dT/dx at x=1-d ; regular solution
        g=s.g(mpf(-1),f,Q)+[0]*80; b=s.B/s.D; a=[T]
        for n in range(79): a.append(((n*(n+1)+b)*a[n]-g[n])/(2*(n+1)**2))
        v,w=ev(a,d); return v,-w
def ev(a,t):
    v=d=mpf(0)
    for k in reversed(a): d,v=v+t*d,k+t*v
    return v,d
def ocean(mod,Tp,Q,b):
    """icy pole Tp, one crossing r, continue warm to b. returns r,T(b),T'(b)"""
    f=lambda d: mod.pole(Tp,mod.fi,Q,d)[0]-mod.hs
    lo,hi=mpf('.05'),1-b
    # bisection then secant
    for _ in range(12):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    d=findroot(f,(lo,hi)); r=1-d; y,v=mod.pole(Tp,mod.fi,Q,d)
    x=r
    n=6
    for i in range(n):
        z=r+(b-r)*(i+1)/n; y,v=ev(mod.ser(x,y,v,mod.fs,Q),z-x); x=z
    return r,y,v
def newton(F,x,tol=mpf(10)**-26,it=14,h=mpf(10)**-14,fast=False):
    n=len(x)
    for _ in range(it):
        f0=F(x)
        J=matrix(n,n)
        for j in range(n):
            xp=list(x); xm=list(x); hh=h*max(1,abs(x[j])); xp[j]+=hh; xm[j]-=hh
            fp,fm=F(xp),F(xm)
            for i in range(n): J[i,j]=(fp[i]-fm[i])/(2*hh)
        dx=lu_solve(J,-matrix(f0)); x=[a+b for a,b in zip(x,dx)]
        if max(abs(t) for t in dx)<tol: return x
    raise ValueError(('newton',dx))
def land(mod,x,y,v,s,n,Q,end):
    """n crossings then continue to end. y = T"""
    eq=None; atz=(y==mod.hl)
    for i in range(n+1):
        a=mod.ser(x,y,v,mod.fl if s>0 else mod.fi,Q,M=30); a0=list(a); a0[0]-=mod.hl
        if i==n:
            if x<=0<=end: eq=ev(a,-x)[0]
            return ev(a,end-x)+(x,eq,v)
        t=(-a0[1]-s*sqrt(a0[1]**2-4*a0[2]*a0[0]))/(2*a0[2])
        for _ in range(9):
            u,w=ev(a0,t); t-=u/w
            if abs(u/w)<mpf(10)**-31: break
        assert t>0
        if x<=0<=x+t: eq=ev(a,-x)[0]
        x,y,v,s=x+t,mod.hl,ev(a0,t)[1],-s
def qstar(mod,Tp,Q):
    return newton(lambda z:(lambda o:[o[1]-mod.hl,o[2]])(ocean(mod,z[0],z[1],mod.c)),[mpf(Tp),mpf(Q)])
def flux(mod,y,Q,b,Tp0):   # a*dT/dx at coast for T(b)=hl+y
    z=findroot(lambda t:ocean(mod,t,Q,b)[1]-mod.hl-y,(Tp0,Tp0+mpf(10)**-4)); return mod.D*(1-b*b)*ocean(mod,z,Q,b)[2]
def consts(mod,Tps,Qs):
    c=mod.c; h=mpf(10)**-9
    P=(flux(mod,0,Qs+h,c,Tps)-flux(mod,0,Qs-h,c,Tps))/(2*h)
    Pb=(flux(mod,0,Qs,c+h,Tps)-flux(mod,0,Qs,c-h,Tps))/(2*h)
    S=lambda x:mod.s0-mod.s2*x*x
    bp=lambda x:mod.fl*Qs*S(x)-mod.A-mod.B*mod.hl; bm=lambda x:mod.A+mod.B*mod.hl-mod.fi*Qs*S(x)
    a=lambda x:mod.D*(1-x*x); d=lambda x:cbrt(a(x)/(1/bp(x)+1/bm(x)))
    L=quad(lambda x:d(x)**2/a(x),[0,c]); Rr=2*d(c)*L/P; V=-Pb/P
    Ap=L**2*d(0)**2/(2*a(0)*bp(0)); Am=L**2*d(0)**2/(2*a(0)*bm(0))
    return dict(P=P,L=L,R=Rr,V=V,Ap=Ap,Am=Am,C=Rr/abs(V)/cos(mod.ang),bp0=bp(mpf(0)),bm0=bm(mpf(0)))

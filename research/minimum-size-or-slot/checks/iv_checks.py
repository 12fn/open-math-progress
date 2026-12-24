"""Interval checks, written from the definitions with mpmath.iv (no code shared with cert.cpp).
 1. m=.38: every single minimum size, at every food level, yields less than one explicit four-piece rule.
 2. plaice: the simple condition D(f)>=xb^3/(1+3k) at every food level (A=inf and A=3.6, two values of r).
 3. plaice without a cap on fishing: the best food level is unique; enclosure of the limiting minimum size."""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
from mpmath import iv, mp
iv.dps=25; mp.dps=25
I=lambda s:iv.mpf(s)
lo=lambda x:float(mp.mpf(x.a)); hi=lambda x:float(mp.mpf(x.b)); H=lambda a,b:iv.mpf([a,b])
INF=None
def out(v,side,d):   # round outwards to d decimals for printing
    w=round(float(v),d); return w if (w-float(v))*side>=0 else w+side*10.0**-d
def integ(n,d,c,k,a,b):
    """int_a^b e^{-c t}(1-d e^{-k t})^n dt , b=None is infinity"""
    C=[1,n,n*(n-1)//2,n*(n-1)*(n-2)//6][:n+1]; s=I(0)
    for j in range(n+1):
        e=c+j*k; v=iv.exp(-e*a)-(I(0) if b is None else iv.exp(-e*b)); s+=(-1)**j*C[j]*d**j*v/e
    return s

def part1():
    k,phi,m,r,h=I('0.2'),I('0.3'),I('0.38'),I(156),I('0.003'); one=I(1)
    # explicit rule: fish at phi between ages a1,a2 and beyond a3; a3 is solved so that R=B lies in the enclosure
    f=I('0.98075'); mu=m/f; am=-iv.log(1-mu)/k; Bh=1/(r*f**4); a1,a2=I('1.911'),I('2.224')
    c=1+phi; th=iv.exp(-phi*(a2-a1))
    def Radult(a3): return th*(integ(3,one,one,k,am,a3)+iv.exp(phi*a3)*integ(3,one,c,k,a3,INF))
    l,u=lo(am)+1e-9,20.0
    for _ in range(70):
        z=(l+u)/2
        if lo(Radult(I(z))-Bh)>0: u=z
        else: l=z
    L=l
    while not hi(Radult(I(L))-Bh)<0: L-=1e-12
    a3=H(L,u); assert u-L<1e-9
    E=integ(2,one,one,k,I(0),a1)+iv.exp(phi*a1)*integ(2,one,c,k,a1,a2)+th*(integ(2,one,one,k,a2,a3)+iv.exp(phi*a3)*integ(2,one,c,k,a3,INF))
    N=phi*(iv.exp(phi*a1)*integ(3,one,c,k,a1,a2)+th*iv.exp(phi*a3)*integ(3,one,c,k,a3,INF))
    Y4=(1-h*f/(1-f))*N/E; print("m=.38 four-piece rule yields",lo(Y4),hi(Y4))
    goal=lo(Y4)*0.998
    def Q(c0): # yield per food (scaled) of the single rule with switch age c0
        g=integ(3,one,c,k,c0,INF)*iv.exp(phi*c0); return phi*g/(integ(2,one,one,k,I(0),c0)+iv.exp(phi*c0)*integ(2,one,c,k,c0,INF))
    def R(c0,am): # births integral, increasing in c0 and in f (am decreasing)
        if hi(c0)<=lo(am): return iv.exp(phi*c0)*integ(3,one,c,k,am,INF)
        if lo(c0)>=hi(am): return integ(3,one,one,k,am,c0)+iv.exp(phi*c0)*integ(3,one,c,k,c0,INF)
        return H(lo(iv.exp(phi*c0)*integ(3,one,c,k,am,INF)),hi(integ(3,one,one,k,am,INF)))
    AM=lambda ff:-iv.log(1-m/I(ff))/k; BH=lambda ff:1/(r*I(ff)**4)
    def cbound(ff,side,g): # rigorous bound on the switch age at food ff: side -1 below, +1 above
        a=AM(ff);b=BH(ff); l,u=0.0,60.0
        if side>0 and not lo(R(I(u),a)-b)>0: return None # no viable stock provable: treat as infinite age
        for _ in range(45):
            z=(l+u)/2; v=R(I(z),a)-b
            if side<0:
                if hi(v)<0: l=z
                else: u=z
            else:
                if lo(v)>0: u=z
                else: l=z
        return l if side<0 else u
    f1=lo(1/(1+h)); ff=f1; n=0; worst=0; st=1e-3; f0=None
    # crude: Q<=3k (Lemma 3, xb=0)
    while True:
        fa=ff-st; n+=1; assert n<40000
        z1=(1-h*I(fa)/(1-I(fa)))
        if hi(z1*3*k)<goal: ff=fa; continue
        rho_b=integ(3,one,one,k,AM(ff),INF)-BH(ff)
        if hi(rho_b)<0: f0=ff; break                  # no stock at ff nor below (rho increases with f)
        a=cbound(fa,+1,0); b=cbound(ff,-1,0)           # switch age decreases with f
        if hi(z1)<=0: ok=True
        elif a is None: q=None; ok=False
        else:
            m0=H(b,a); y=hi(z1*Q(m0)); ok=y<goal
            if ok: worst=max(worst,y)
        if not ok and a is None:                       # near f0: fished survivors old; bound yield by e^{-c}/food
            y=hi(z1*iv.exp(-I(b))/integ(2,one,one,k,I(0),I(b))); ok=y<goal
        if ok: ff=fa; st=min(1e-3,st*1.6)
        else:
            st/=2; assert st>1e-9,(ff,a,b,y)
    print("m=.38: all single sizes at all food levels yield <",worst,"<.998*",lo(Y4),"; cells",n,"; no stock below f=",f0)
    assert worst<goal

def plaice(A,r,m='0.266',xb='0.01'):
    k=I(5)/6; m=I(m); xb=I(xb); r0=r; r=I(r); rhs=xb**3/(1+3*k); need=None; ff=1.0; n=0; smallest=9; st=1e-2
    def am(f): return iv.log((f-xb)/(f-m))/k
    Ab=None if A is None else I(A)
    def adult(f,b): return f**3*integ(3,(f-xb)/f,I(1),k,am(f),b)   # f a point interval
    while True:
        n+=1; assert n<20000
        fp=I(ff)
        if ff-st<=float(mp.mpf(m.b))+1e-6: st/=2; continue
        if hi(r*fp*adult(fp,Ab))<1: break                # no unfished stock here or below
        fa=ff-st; F=H(fa,ff)
        # a_inf(f) decreases with f: lower bound over the cell from the right end point ff
        l,u=lo(am(fp)),(60.0 if A is None else float(A))
        for _ in range(45):
            z=(l+u)/2
            if hi(r*fp*adult(fp,I(z)))<1: l=z
            else: u=z
        # D >= int_0^l (x-m)x^2 e^{-a}, since the integrand is >=0 beyond a_m; D(l) is evaluated in mean-value form in f
        def D(f):
            d=(f-xb)/f; L=I(l); return f**3*integ(3,d,I(1),k,I(0),L)-m*f**2*integ(2,d,I(1),k,I(0),L)
        v=lo(D(F)-rhs)
        if l>=hi(am(I(fa))) and v>0: smallest=min(smallest,v); ff=fa; st=min(1e-2,st*1.5)
        else: st/=2; assert st>1e-8,(ff,v)
    assert ff<.6 and n>10,(ff,n)   # the scan must really have gone down from f=1 to the viability limit
    print("plaice A=%s r=%s: D-xb^3/(1+3k)>0 at every food level f in [%.6f,1]; cells %d; least lower bound %.3g"%(A,r0,ff,n,smallest))

def uncapped(r='108.858',h='0.25',m='0.266',xb='0.01'):
    # Y(f)=(1-z)/f * e^{-c}x(c)^3/int_0^c e^{-a}x^2 , r f int_{am}^c e^{-a}x^3=1. Derivative in f by hand.
    k=I(5)/6; m,xb,r,h=I(m),I(xb),I(r),I(h)
    def cell(fa,fb):
        def cs(f,side):
            f=I(f); l,u=hi(iv.log((f-xb)/(f-m))/k),60.0
            if side>0 and not lo(r*f**4*integ(3,(f-xb)/f,I(1),k,iv.log((f-xb)/(f-m))/k,I(u)))>1: return None
            for _ in range(45):
                z=(l+u)/2; v=r*f**4*integ(3,(f-xb)/f,I(1),k,iv.log((f-xb)/(f-m))/k,I(z))
                if side<0:
                    if hi(v)<1: l=z
                    else: u=z
                else:
                    if lo(v)>1: u=z
                    else: l=z
            return l if side<0 else u
        a=cs(fb,-1); b=cs(fa,+1)
        if b is None: return None
        c=H(a,b); f=H(fa,fb); T=iv.exp(-k*c); x=f-(f-xb)*T; am=iv.log((f-xb)/(f-m))/k
        def P(n,j,A0,A1): # int e^{-a}(1-e^{-ka})^j x^n
            s=I(0); d=(f-xb)/f
            s=f**n*integ(n,d,I(1),k,A0,A1)
            if j: s-=f**n*integ(n,d,1+k,k,A0,A1)
            return s
        z=I(0); lnr=1/f; Rm=P(3,0,am,c); dam=(m-xb)*(-1)/((f-xb)*(f-m))/k   # d am/df = [1/(f-xb)-1/(f-m)]/k
        # births: f*Rm const. Rm+f(e^{-c}x^3 c' - e^{-am}m^3 am' + 3 int e^{-a}x^2(1-tau))=0
        cp=(-(Rm/f)+iv.exp(-am)*m**3*dam-3*P(2,1,am,c))/(iv.exp(-c)*x**3)
        E=P(2,0,z,c); dE=iv.exp(-c)*x**2*cp+2*P(1,1,z,c)
        dx=(1-T)+k*(f-xb)*T*cp
        oz=1-h*f/(1-f); doz=-h/(1-f)**2
        dl=doz/oz-1/f-cp+3*dx/x-dE/E
        return dl,x,oz
    f1=lo(1/(1+h)); return cell,f1
def part3():
    cell,f1=uncapped(); f=f1-1e-4; st=1e-3; signs=[]; n=0; last=None
    while True:
        n+=1; assert n<60000
        if f-st<0.268: break
        c=cell(f-st,f)
        if c is None:
            st/=2
            if st<1e-7: break
            continue
        dl,x,oz=c
        s=1 if lo(dl)>0 else (-1 if hi(dl)<0 else 0)
        if s==0:
            if st>2e-5: st/=2; continue
        if not signs or signs[-1][0]!=s: signs.append([s,f-st,f,lo(x),hi(x)])
        else: signs[-1][1]=f-st; signs[-1][3]=min(signs[-1][3],lo(x)); signs[-1][4]=max(signs[-1][4],hi(x))
        f-=st; st=min(1e-3,st*1.5)
    print("uncapped plaice, sign of d log Y/df from right to left (sign, f range, range of size):",signs,"stopped at f=",f,"cells",n)
    zero=[t for t in signs if t[0]==0]; L=min(t[1] for t in zero); U=max(t[2] for t in zero)
    assert all(t[0]>0 for t in signs if t[2]<=L) and all(t[0]<0 for t in signs if t[1]>=U)
    c2=lambda a,b:second(a,b); N=40; w=(U-L)/N; tops=[c2(L+i*w-1e-12,L+(i+1)*w+1e-12) for i in range(N)]; assert max(tops)<0
    # left end piece (f0,f_stop): switch age at least c(f_stop); there Y<=(1-z) e^{-c}f^2/int_0^c e^{-a}x^2 is far below the best
    print("critical points lie in [%.7f,%.7f], where (log Y)''<=%.4g: one maximiser there"%(out(L,-1,7),out(U,1,7),max(tops)))
    k=I(5)/6;m=I('0.266');xb=I('0.01');r=I('108.858');h=I('0.25'); F=I(f); l,u=0.4,60.0
    for _ in range(50):
        z=(l+u)/2; v=r*F**4*integ(3,(F-xb)/F,I(1),k,iv.log((F-xb)/(F-m))/k,I(z))
        if hi(v)<1: l=z
        else: u=z
    fl=I('0.4733'); yend=hi(iv.exp(-I(l))*F**2*(F/fl)/integ(2,(fl-xb)/fl,I(1),k,I(0),I(1))/fl**2); assert yend<0.3
    # lower bound for the best
    fm=I((L+U)/2); l,u=0.4,60.0
    for _ in range(60):
        z=(l+u)/2; v=r*fm**4*integ(3,(fm-xb)/fm,I(1),k,iv.log((fm-xb)/(fm-m))/k,I(z))
        if hi(v)<1: l=z
        else: u=z
    c=H(l,u+1e-9); x=fm-(fm-xb)*iv.exp(-k*c); Yb=(1-h*fm/(1-fm))/fm*iv.exp(-c)*x**3/(fm**2*integ(2,(fm-xb)/fm,I(1),k,I(0),c)); print("best uncapped yield about",Yb,"left end piece <=",yend)
    print("limit size in [%.6f,%.6f]"%(out(min(t[3] for t in zero),-1,6),out(max(t[4] for t in zero),1,6))); assert yend<lo(Yb)
    return signs
class J: # interval 2-jet in f: value, first, second derivative
    def __init__(s,a,b=0,c=0): s.v=(iv.mpf(a),iv.mpf(b),iv.mpf(c))
    def __add__(s,o): o=o if isinstance(o,J) else J(o); return J(*[p+q for p,q in zip(s.v,o.v)])
    __radd__=__add__
    def __neg__(s): return J(*[-p for p in s.v])
    def __sub__(s,o): return s+(-(o if isinstance(o,J) else J(o)))
    def __rsub__(s,o): return J(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,J) else J(o); a,b,c=s.v; p,q,t=o.v; return J(a*p,a*q+b*p,a*t+2*b*q+c*p)
    __rmul__=__mul__
    def inv(s): a,b,c=s.v; return J(1/a,-b/a**2,2*b**2/a**3-c/a**2)
    def __truediv__(s,o): o=o if isinstance(o,J) else J(o); return s*o.inv()
    def exp(s): a,b,c=s.v; e=iv.exp(a); return J(e,e*b,e*(c+b*b))
    def log(s): a,b,c=s.v; return J(iv.log(a),b/a,c/a-(b/a)**2)
def second(fa,fb):
    """upper bound of (log Y)'' on [fa,fb] for the uncapped one-size plaice rule"""
    k=I(5)/6;m=I('0.266');xb=I('0.01');r=I('108.858');h=I('0.25'); f=J(H(fa,fb),1); d=J(xb)-f
    am=((f-xb)*((f-m).inv())).log()*(1/k)
    def prim(n,a): # f^n * int^a e^{-t}(1-D e^{-kt})^n = antiderivative, D=(f-xb)/f
        s=J(0); C=[1,n,n*(n-1)//2,n*(n-1)*(n-2)//6][:n+1]
        for j in range(n+1):
            t=J(C[j])
            for _ in range(j): t=t*d
            for _ in range(n-j): t=t*f
            s=s-t*((a*(-(1+j*k))).exp())*(1/(1+j*k))
        return s
    def G(c): return f*(prim(3,c)-prim(3,am))*r-1
    # enclosure of c on the cell, by monotonicity (c decreases with f)
    def root(ff,side):
        F=I(ff); l,u=hi(iv.log((F-xb)/(F-m))/k),60.0
        for _ in range(45):
            z=(l+u)/2; v=r*F**4*integ(3,(F-xb)/F,I(1),k,iv.log((F-xb)/(F-m))/k,I(z))
            if (hi(v)<1 if side<0 else not lo(v)>1): l=z
            else: u=z
        return l if side<0 else u
    c0=H(root(fb,-1),root(fa,1)); x=f.v[0]-(f.v[0]-xb)*iv.exp(-k*c0); Gc=r*f.v[0]*iv.exp(-c0)*x**3
    c1=-G(J(c0)).v[1]/Gc; c2=-G(J(c0,c1)).v[2]/Gc; c=J(c0,c1,c2)
    X=f-(f-xb)*((c*(-k)).exp()); E=prim(2,c)-prim(2,J(0)); Y=(J(1)-J(h)*f/(J(1)-f)).log()-f.log()-c+3*X.log()-E.log()
    return hi(Y.v[2])
if __name__=="__main__":
    w=sys.argv[1] if len(sys.argv)>1 else "123"
    if not set(w)<=set("123") or not w: sys.exit("usage: iv_checks.py [any of the digits 1 2 3]")
    if "1" in w: part1()
    if "2" in w:
        plaice(None,'108.858'); plaice(None,'124.2'); plaice('3.6','124.2')
    if "3" in w: part3()

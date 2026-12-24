"""Interval certificate for the four examples in section I of proof.md (additive growth, six-vertex network, no ants inside at time 0,
f0=b0). Uses the mirror symmetry of the start. Runs to a time T with outward rounding (mpmath.iv, 300 bits) and then tests
the hypotheses of Lemma I.3. cert_full.py repeats this without the symmetry and compares."""
import sys
if not __debug__: sys.exit("refuses to run under -O")
from mpmath import iv, mp
iv.prec=300; mp.prec=300
I=lambda a,b=1: iv.mpf(a)/iv.mpf(b)
def lemma(eps,al,fT,fT1,fT2,x,q,y,U,X,Fa,Fb,o):
    """None, or the numbers of the lemma if its hypotheses hold for certain (worst ends of all intervals)"""
    up=lambda z: iv.mpf(z.b); lo=lambda z: iv.mpf(z.a); mx=lambda *z: iv.mpf(max(w.b for w in z))
    S=U+X; D=abs(U-X)
    nu=mx(I(0),o-y,fT2-Fb,fT1-Fa); om=up((al*(1+1/eps)+nu/2+I(6,5)*x)/fT)
    if om.b>=.15: return None
    eta=up((1/(1-om)-1)/2)
    v=lo(D/(2*S))
    for k in (I(1,8),I(1,4),I(1,2),I(3,4)):                  # try 1-r = k*(eps*v)^2 for several k; r below stands for 1-r
        r=lo(k*eps**2*v**2)
        if r.a<=0: return None
        Gam=up(6*x/r); E=up(mx(I(0),S-q)+Gam); Sm=lo(S-Gam-E)
        if Sm.a<=0: continue
        c1=(S+2*Gam)/Sm; c2=D-2*Gam
        if c1.b<=I(7,5).a and c2.a>0 and eta.b<=I(1,10).a:
            lhs=(1+eps*(eta-I(1,2)+(S+2*Gam)/(2*Sm)))**2-eps**2*(c2/(2*S))**2
            if lhs.b<=(1-r).a: return dict(one_minus_r=r.a,eta=eta.b,Gam=Gam.b,lhs=lhs.b)
    return None
def cert(eps,al,x0,q0,y0,Tmax,every,quiet=False):
    x,q,y=I(x0),I(q0),I(y0); U=X=Fa=Fb=I(0); f0=I(1)
    for t in range(Tmax+1):
        f=f0+al*t
        if t>2 and t%every==0:
            o=2*al*t+2*f0-2*al-2*al/eps
            w=lemma(eps,al,f,f-al,f-2*al,x,q,y,U,X,Fa,Fb,o)
            if w:
                if not quiet:
                    print("  certified at T=%d: x=%s q=%s y=%s U=%s X=%s"%((t,)+tuple(mp.nstr(mp.mpf(z.mid),6) for z in (x,q,y,U,X))),
                          "1-r>=%s eta<=%s Gam<=%s"%tuple(mp.nstr(mp.mpf(w[k]),4) for k in ("one_minus_r","eta","Gam")),"max width",mp.nstr(max(mp.mpf(z.delta) for z in (x,q,y,U,X)),2),flush=True)
                w["T"]=t; w["state"]=(x,q,y,U,X,Fa,Fb); return w
        h=1/(1+y/x); hc=1/(1+x/y); g=1/(1+x/q); gc=1/(1+q/x)   # shares, each without cancellation
        x,q,y,U,X,Fa,Fb=(x*(1-eps+eps*(f/(x+y)+U/(x+q))),(1-eps)*q+eps*(U*g+X),(1-eps)*y+eps*(f*hc+Fb),f*h+X,U*g,f*hc,Fa)
    return None
if __name__=="__main__":
    for eps,al,q0,Tmax,T,dig in [(I(1,2),I(1,10**4),10**20,6000,4640,"5.00849e-9"),(I(9,10),I(1,10**4),10**20,4000,2880,"1.97247e-7"),
                                 (I(1,10),I(1,10**7),10**40,1000,560,"3.55931e-13"),(I(1,2),I(1,100),10**30,6000,4060,"6.54178e-12")]:
        print("delta",mp.nstr(1-mp.mpf(eps.mid),4),"alpha",mp.nstr(mp.mpf(al.mid),4),"start: 1 on s-u, u-d; 2 on s-a, a-b, b-d; %.0e on the cycle; f0=b0=1; no ants inside"%q0)
        w=cert(eps,al,1,q0,2,Tmax,10); assert w,"not certified"
        assert w["T"]==T,(w["T"],T); assert abs(mp.mpf(w["state"][0].mid)/mp.mpf(dig)-1)<mp.mpf("1e-5"),dig
    print("ALL OK")

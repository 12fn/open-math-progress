"""A second certificate for the four examples in section I of proof.md, written separately from cert_I.py.
The full model on the six-vertex network is stepped with decimal intervals (lower end rounded down, upper end rounded up),
all 7 scents and all 8 groups of ants on their own, no mirror symmetry. The mirror pairs must then overlap.
Lemma I.3 is tested by code written from its text. After that cert_I.py is compared with this program, number by number.
usage: cert_full.py            certify the four starts and compare with cert_I.py
       cert_full.py planted    plant five errors in cert_I.py, one at a time; each must be noticed
Every number is positive, so no interval ever contains 0 and each operation is monotone."""
import sys
if not __debug__: sys.exit("refuses to run under -O")
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction as Q
DIG=150
dn=Context(prec=DIG,rounding=ROUND_FLOOR,Emin=-10**8,Emax=10**8); up=Context(prec=DIG,rounding=ROUND_CEILING,Emin=-10**8,Emax=10**8)
class P:                                                     # an interval [a,b] with 0 <= a <= b
    __slots__=("a","b")
    def __init__(s,a,b=None): s.a=D(a); s.b=D(a if b is None else b)
    def __add__(s,o): return P(dn.add(s.a,o.a),up.add(s.b,o.b))
    def __mul__(s,o): return P(dn.multiply(s.a,o.a),up.multiply(s.b,o.b))
    def __truediv__(s,o): return P(dn.divide(s.a,o.b),up.divide(s.b,o.a))
one=P(1)
def share(p,q): return one/(one+q/p)                         # p/(p+q), each number used once
def walk(delta,al,Q0,T):
    """state at time T; start: scent 1 on su, ud; 2 on sa, ab, bd; Q0 on ux, xu; nobody inside; f0=b0=1"""
    de=P(delta); ep=P(D(1)-D(delta)); al=D(al); zero=P(0)
    su=ud=P(1); sa=ab=bd=P(2); ux=xu=P(Q0); Fu=Fx=Fa=Fb=Bu=Bx=Ba=Bb=zero
    for t in range(T):
        f=b=P(1+al*t)                                        # exact
        f_su=f*share(su,sa); f_sa=f*share(sa,su); f_ud=Fu*share(ud,ux); f_ux=Fu*share(ux,ud)
        b_ud=b*share(ud,bd); b_bd=b*share(bd,ud); b_su=Bu*share(su,xu); b_xu=Bu*share(xu,su)
        # scent: x*(delta + eps*(ants per scent)) for the two edges of the short path, so that x enters once
        nsu=su*(de+ep*(f/(su+sa)+Bu/(su+xu))); nud=ud*(de+ep*(Fu/(ud+ux)+b/(ud+bd)))
        nux=de*ux+ep*(f_ux+Bx); nxu=de*xu+ep*(Fx+b_xu)
        nsa=de*sa+ep*(f_sa+Ba); nab=de*ab+ep*(Fa+Bb); nbd=de*bd+ep*(Fb+b_bd)
        Fu,Fx,Fa,Fb,Bu,Bx,Bb,Ba=f_su+Fx,f_ux,f_sa,Fa,b_ud+Bx,b_xu,b_bd,Bb
        su,ud,ux,xu,sa,ab,bd=nsu,nud,nux,nxu,nsa,nab,nbd
    return dict(su=su,ud=ud,ux=ux,xu=xu,sa=sa,ab=ab,bd=bd,Fu=Fu,Fx=Fx,Fa=Fa,Fb=Fb,Bu=Bu,Bx=Bx,Ba=Ba,Bb=Bb)
def width(z): return (z.b-z.a)/z.b
def mirror(s):
    """the pairs that mirror symmetry makes equal must overlap; returns the common parts as exact fractions"""
    out={}
    for n,p,q in (("x","su","ud"),("q","ux","xu"),("y","sa","bd"),("U","Fu","Bu"),("X","Fx","Bx"),("Fa","Fa","Bb"),("Fb","Fb","Ba")):
        lo,hi=max(s[p].a,s[q].a),min(s[p].b,s[q].b); assert lo<=hi,("mirror pair apart",p,q)
        assert lo==0 or (hi-lo)/hi<D("1e-30"); out[n]=(Q(lo),Q(hi))
    return out
def lemma(z,delta,al,T,r):
    """hypotheses of Lemma I.3 at time T for the exact number r; bounds are exact fractions; returns the smallest eta or None"""
    e=1-Q(delta); al=Q(al); f=1+al*T; x,q,y,U,X,Fa,Fb=(z[k] for k in ("x","q","y","U","X","Fa","Fb"))
    Slo,Shi=U[0]+X[0],U[1]+X[1]; Dlo=max(U[0]-X[1],X[0]-U[1])            # |U-X| >= Dlo
    Gam=6*x[1]/(1-r); E=max(Q(0),Shi-q[0])+Gam; Sm=Slo-Gam-E
    if Sm<=0 or (Shi+2*Gam)/Sm>Q(7,5) or Dlo<=2*Gam: return None
    o=2*al*T+2-2*al-2*al/e; nu=max(Q(0),o-y[0],f-2*al-Fb[0],f-al-Fa[0]); om=(al*(1+1/e)+nu/2+Q(6,5)*x[1])/f
    if om>=1: return None
    eta=1/(2*(1-om))-Q(1,2)
    if eta>Q(1,10): return None
    L=(1+e*(eta-Q(1,2)+(Shi+2*Gam)/(2*Sm)))**2-e*e*((Dlo-2*Gam)/(2*Shi))**2
    return (eta,Gam,L) if L<=r else None
def near(v,n=30):
    """a fraction with few digits just below v"""
    k=0
    while v*10**k<1: k+=1
    return Q(int(v*10**(k+n)),10**(k+n))
def own(z,delta,al,T):
    S=(z["U"][1]+z["X"][1]); d=max(z["U"][0]-z["X"][1],z["X"][0]-z["U"][1]); v=((1-Q(delta))*d/S)**2
    for c in (Q(1,8),Q(1,16),Q(3,16),Q(1,32),Q(7,32)):
        r=1-near(v*c); w=lemma(z,delta,al,T,r)
        if w: return r,w
    return None
STARTS=[("0.5","1e-4",10**20,4640,"5.00849e-9"),("0.1","1e-4",10**20,2880,"1.97247e-7"),("0.9","1e-7",10**40,560,"3.55931e-13"),("0.5","1e-2",10**30,4060,"6.54178e-12")]
def compare(mod,z,delta,al,Q0,T):
    """run cert_I (module mod) on the same start and compare state and lemma numbers; returns None or what differs"""
    from mpmath import mp,mpf
    mp.prec=400; I=mod.I; e=1-Q(delta); a=Q(al); res=mod.cert(I(e.numerator,e.denominator),I(a.numerator,a.denominator),1,Q0,2,T,T,quiet=True)
    if res is None: return "not certified there"
    conv=lambda m:Q(int(m.man)*(1 if m._mpf_[0]==0 else -1))*Q(2)**int(m.exp)
    for n,v in zip(("x","q","y","U","X","Fa","Fb"),res["state"]):
        lo,hi=conv(mpf(v.a)),conv(mpf(v.b))
        if lo>z[n][1] or hi<z[n][0]: return "state: "+n
    r=1-conv(mpf(res["one_minus_r"])); w=lemma(z,delta,al,T,r)
    if w is None: return "lemma: its r is not accepted"
    for n,mine,theirs in (("eta",w[0],res["eta"]),("Gam",w[1],res["Gam"]),("left side of (iii)",w[2],res["lhs"])):
        if abs(conv(mpf(theirs))-mine)>Q(1,10**25)*max(abs(mine),Q(1,10**40)) : return "lemma: "+n
    return None
if __name__=="__main__":
    import cert_I
    mode=sys.argv[1:] ; assert mode in ([],["planted"])
    states=[]
    for delta,al,Q0,T,dig in (STARTS if not mode else STARTS[:1]):
        s=walk(delta,al,Q0,T); z=mirror(s); w=own(z,delta,al,T); assert w,("not certified",delta,al,T)
        x="%.5e"%float(z["x"][0]); assert abs(z["x"][0]/Q(dig)-1)<Q(1,10**5),(x,dig)
        big=max(width(v) for v in s.values() if v.b>0)
        print("delta %s alpha %s Q %.0e: certified at T=%d, scent on s-u = %s, 1-r = %.3e, eta = %.2e, largest relative width %.0e"%(delta,al,Q0,T,x,float(1-w[0]),float(w[1][0]),big),flush=True)
        states.append((z,delta,al,Q0,T))
    if not mode:
        for st in states: d=compare(cert_I,*st); assert d is None,d
        print("cert_I.py gives the same states and the same lemma numbers"); print("ALL OK")
    else:
        import inspect,types
        src=inspect.getsource(cert_I); st=states[0]; assert compare(cert_I,*st) is None
        for name,old,new in (("wrong delay on the long path","f*hc,Fa)","f*hc,f*hc)"),("ants lost at u","f*h+X,U*g","I(99,100)*(f*h+X),U*g"),
                             ("Gam too small","Gam=up(6*x/r)","Gam=up(3*x/r)"),("eta left out of (iii)","(eta-I(1,2)+","(I(0)-I(1,2)+"),("|Delta| term doubled","(c2/(2*S))**2","2*(c2/(2*S))**2")):
            assert src.count(old)==1,(name,src.count(old)); m=types.ModuleType("bad"); m.__dict__["__name__"]="bad"; exec(src.replace(old,new),m.__dict__)
            d=compare(m,*st); print("planted: %-32s noticed: %s"%(name,d)); assert d is not None,name
        print("ALL OK")

"""Interval certificate (Arb balls) for Lemma D (shoes-every-n.md, Section 10), s in [1/50,1].
Claim: for every integer N>=1  S(N)=sum_{i<=N} phi(i) <= L(N)=max_K (N F_K - C_K),  phi(a)=(1-exp(-s sqrt a))^2.
Part 1, s in [3/10,1]: every N with s sqrt N <= t*, exact sums, some K.
Part 2, s in [1/50,3/10]: N<=3 one by one, then on [M(M-1),M(M+1)] the bound with K=M at both ends
   (N -> N F_K-C_K-S(N) is concave), S(M(M+1)) <= sum_{m<=M} 2m phi(m^2+1/2) (Jensen).
Beyond t*: 4 e^{-t}(1+t) <= T(s) with t=s sqrt N.
Each s-box is handled by the mean value form: value at the centre + ball(derivative on the box)*radius."""
import sys
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
from flint import arb, arb_series, ctx, fmpq
ctx.prec=100
class D2:
    __slots__=("v","w","d")            # v: value at centre, w: value on the box, d: derivative on the box
    def __init__(s,v,w,d): s.v,s.w,s.d=v,w,d
    def __add__(a,b):
        if not isinstance(b,D2): return D2(a.v+b,a.w+b,a.d)
        return D2(a.v+b.v,a.w+b.w,a.d+b.d)
    __radd__=__add__
    def __neg__(a): return D2(-a.v,-a.w,-a.d)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,D2): return D2(a.v*b,a.w*b,a.d*b)
        return D2(a.v*b.v,a.w*b.w,a.d*b.w+a.w*b.d)
    __rmul__=__mul__
    def inv(a): return D2(1/a.v,1/a.w,-a.d/(a.w*a.w))
    def exp(a): e=a.w.exp(); return D2(a.v.exp(),e,e*a.d)
def low(z,r):  # certified lower bound of z on the box
    m=z.v+z.d*arb(0,r)
    return m.lower()
def cert(lo,hi,part):
    lo=arb(lo);hi=arb(hi); mid=((lo+hi)/2).mid(); r1,r2=(hi-mid).upper(),(mid-lo).upper(); r=r1 if r1>r2 else r2   # mid is rounded, so take the larger side
    s=D2(mid,mid+arb(0,r),arb(1)); q=(s+1).inv(); x=1-q
    phi=lambda a: (lambda e:(1-e)*(1-e))((-(s*arb(a).sqrt())).exp())
    w=s.w; T=arb(1)/2+(1+w)/(2+w)-1/(1+w)-w*w/2
    # smallest t (multiple of 1/16) with the tail inequality
    t=arb(1)
    while not (4*(-t).exp()*(1+t)<=T): t+=arb(1)/16
    Rm=(t/lo)                      # sqrt N <= Rm must be handled
    uk=D2(arb(1),arb(1),arb(0)); Cs=[];Fs=[];C=None;worst=None
    def group(k):
        nonlocal uk,C
        W=x*uk*((1-uk)*q*(k+1)+(q-uk)*k)*k
        C=W if C is None else C+W
        uk=uk*q; Fs.append((1-uk)*(1-uk)); Cs.append(C)
    def ok(z,scale):
        nonlocal worst
        l=low(z,r)
        if not l>0: return False
        f=float(l)*scale
        if worst is None or f<worst: worst=f
        return True
    if part==1:
        Nm=int((Rm*Rm).upper().ceil().unique_fmpz()); S=None; K=0; group(0);group(1);K=1
        for N in range(1,Nm+1):
            p=phi(N); S=p if S is None else S+p
            good=False
            for KK in (K,K+1,K+2):
                while len(Fs)<=KK: group(len(Fs))
                if ok(Fs[KK]*N-Cs[KK]-S,1): good=True;K=KK;break
            if not good: return None
        return Nm,worst
    Mm=int(Rm.upper().ceil().unique_fmpz())+1
    for k in range(3): group(k)
    S=None
    for N,Ks in ((1,(1,)),(2,(1,)),(3,(1,2))):
        p=phi(N); S=p if S is None else S+p
        for K in Ks:
            if not ok(Fs[K]*N-Cs[K]-S,1/float(mid)**2): return None
    # block sums start from the exact S(6)
    for N in (4,5,6): S=S+phi(N)
    if not ok(Fs[2]*6-Cs[2]-S,1/float(mid)**2): return None
    for M in range(3,Mm+1):
        group(M)
        if not ok(Fs[M]*(M*(M-1))-Cs[M]-S,1/float(mid)**2/M**2 if M*float(mid)<1 else 1): return None
        S=S+phi(arb(M*M)+arb(1)/2)*(2*M)
        if not ok(Fs[M]*(M*(M+1))-Cs[M]-S,1/float(mid)**2/M**2 if M*float(mid)<1 else 1): return None
    return Mm,worst
def run(a,b,part,h0):
    a=fmpq(*a);b=fmpq(*b);pos=a;h=h0;n=0;mw=None;mn=0
    while pos<b:
        e=min(pos+h,b); z=cert(pos,e,part)
        if z is None:
            h=h/2
            if h<fmpq(1,10**7): print("FAIL near s =",float(pos.p)/float(pos.q));return False
            continue
        n+=1; mn=max(mn,z[0]); mw=z[1] if mw is None else min(mw,z[1]); pos=e; h=min(h*3/2,h0)
        h=fmpq(int(h.p*10**9//h.q),10**9)
    print("OK part",part,"s in [%s,%s]"%(a,b),"boxes",n,"largest",("N" if part==1 else "M"),mn,"smallest scaled margin %.4f"%mw,flush=True)
    return True
if __name__=="__main__":
    if len(sys.argv)>1: sys.exit("certD.py takes no arguments")
    ok=[run((3,10),(1,1),1,fmpq(1,50)),run((1,50),(3,10),2,fmpq(1,100))]
    print("ALL OK" if all(ok) else "SOME FAILED"); sys.exit(0 if all(ok) else 1)

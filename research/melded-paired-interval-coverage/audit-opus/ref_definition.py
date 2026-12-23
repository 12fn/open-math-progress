"""Independent referee check, written from Fay & Lumbard eqs 6-10 only (no Dirichlet reduction, no code from the claim folder).
For integer beta parameters P(T(2B-1) >= D) = A + C*log|D| with A, C rational. A and C are found exactly.
For fixed (n, Delta) the error event of U at level a is a finite union of a-intervals with end points among
 kU = P(TU(2BU-1)>=D), kL = P(TL(2BU-1)>=D), pU. So all levels in (0,1) are tested at once. Same for L from eq 9,
 (not by symmetry), and for the central interval.
usage: ref_definition.py nmax"""
import sys, random
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from mpmath import mp, mpf, log as mlog
mp.dps=80
EPS=mpf(10)**-60
def m_(q): return mpf(q.numerator)/q.denominator
@lru_cache(None)
def cdfpoly(p,q):
    """coeffs in c of P(B <= (1+c)/2), B~Beta(p,q), p,q>=1: sum_{i>=p} C(N,i) u^i (1-u)^(N-i), u=(1+c)/2"""
    N=p+q-1; out=[0]*(N+1)
    for i in range(p,N+1):
        # (1+c)^i (1-c)^(N-i)
        for r in range(i+1):
            for s in range(N-i+1): out[r+s]+=comb(N,i)*comb(i,r)*comb(N-i,s)*(-1)**s
    return [F(v,2**N) for v in out]
def ev(poly,c): 
    r=F(0)
    for a in reversed(poly): r=r*c+a
    return r
def cdfB(p,q,u):   # P(B<=u) for point masses and 0<=u<=1
    if p==0: return F(1)
    if q==0: return F(1) if u>=1 else F(0)
    return ev(cdfpoly(p,q),2*u-1)
@lru_cache(None)
def surv(D,a,b,p,q):
    """P(T(2B-1)>=D), T~Beta(a,b), B~Beta(p,q) independent, generalized; returns mpf (exact combination rounded at 80 digits) and rational or None"""
    def R(x): return (m_(x),x)
    if a==0: return R(F(D<=0))
    if b==0:   # T=1
        if q==0: return R(F(D<=1))
        if p==0: return R(F(D<=-1))
        return R(1-cdfB(p,q,(1+D)/2))
    Tc=lambda t: cdfB(a,b,t)
    if q==0: return R(F(1) if D<=0 else 1-Tc(D))
    if p==0: return R(Tc(-D) if D<0 else F(0) if D>0 else F(0))
    if D==0: return R(1-cdfB(p,q,F(1,2)))
    s=abs(D); poly=cdfpoly(p,q)
    # density of T: K t^(a-1)(1-t)^(b-1); integrate over t in [s,1] times poly(D/t)
    K=F(comb(a+b-2,a-1)*(a+b-1)); A=F(0); C=F(0)
    for j,cj in enumerate(poly):
        if cj==0: continue
        w=cj*D**j
        for i in range(b):
            e=a-1+i-j; g=w*K*comb(b-1,i)*(-1)**i
            if e==-1: C+=g      # -g*log(s)
            else: A+=g*(1-s**(e+1))/(e+1)
    # A - C log s = P(T>=s, B<=(1+D/T)/2)
    if D>0: base=1-Tc(s)
    else: base=F(1)
    if C==0: return (m_(base-A),base-A)
    return (m_(base-A)+m_(C)*mlog(m_(s)),None)
def run(n,D,thetas,mode="paper"):
    cells=[(x,m) for m in range(n+1) for x in range(m+1)]
    up={};lo={};pts=set([mpf(0)])
    for x,m in cells:
        BU=(x+1,m-x); BL=(x,m-x+1); TU=(m+1,n-m); TL=(m,n-m+1)
        if mode=="ctrl_BL": BU=BL
        if mode=="ctrl_TL": TU=TL
        pU=m_(1-cdfB(*BU,F(1,2)) if x<m or mode!="paper" else F(1)) if BU[1] else mpf(1)
        pL=m_(cdfB(*BL,F(1,2)))
        kUU=surv(D,*TU,*BU)[0]; kUL=surv(D,*TL,*BU)[0]
        # P(W<=D) for lower limit: L>D iff P(W<=D)<a  (W has unique quantiles); W=-W', use P(W<=D)=P(T(2(1-B)-1)>=-D)
        jU=surv(-D,*TU,BL[1],BL[0])[0]; jL=surv(-D,*TL,BL[1],BL[0])[0]
        up[x,m]=(pU,kUU,kUL); lo[x,m]=(pL,jU,jL); pts|={pU,kUU,kUL,pL,jU,jL}
    pts=sorted(p for p in pts if 0<=p<1); q=[pts[0]]
    for p in pts[1:]:
        if p-q[-1]>EPS: q.append(p)
    pts=q
    def err(t,a):   # is the cell in error at level a (a not a critical point)
        p,kU,kL=t
        return (kU<a) if p>a else (kL<a)
    worst=dict(U=(mpf(-9),),L=(mpf(-9),),C=(mpf(-9),),G=(mpf(-9),))
    sets=[]
    for i,a0 in enumerate(pts):
        a1=pts[i+1] if i+1<len(pts) else mpf(1); a=(a0+a1)/2
        U=frozenset(c for c in cells if err(up[c],a)); L=frozenset(c for c in cells if err(lo[c],a)); G=frozenset(c for c in cells if up[c][1]<a)
        sets.append((a0,U,L,G))
        # exactly at the critical level a0: events use non strict/strict as in the definition
    for th in thetas:
        be=(1+D/th)/2 if th else F(1,2)
        if not 0<=be<=1: continue
        pr={(x,m):comb(n,m)*th**m*(1-th)**(n-m)*comb(m,x)*be**x*(1-be)**(m-x) for x,m in cells}
        for a0,U,L,G in sets:
            eU=sum((pr[c] for c in U),F(0)); eL=sum((pr[c] for c in L),F(0)); eG=sum((pr[c] for c in G),F(0)); eC=sum((pr[c] for c in U|L),F(0))
            for k,e,l in (("U",eU,a0),("L",eL,a0),("G",eG,a0),("C",eC,2*a0)):
                if k=="C" and a0>=mpf(1)/2: continue
                d=m_(e)-l
                if d>worst[k][0]: worst[k]=(d,n,D,th,mp.nstr(a0,8))
    return worst
if __name__=="__main__":
    nmax=int(sys.argv[1]); random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 7)
    bad=0; combos=0
    for n in range(1,nmax+1):
        W={}
        Ds=[F(k,8) for k in range(-8,9)]+[F(random.randint(-999,999),1000) for _ in range(12)]+[F(1,10**4),F(-1,10**4),F(9999,10**4),F(-9999,10**4)]
        for D in Ds:
            s=abs(D); th=sorted({s+(1-s)*F(k,10) for k in range(11)}|{s+(1-s)*F(1,500),s+(1-s)*F(499,500)})
            w=run(n,D,th); combos+=len(th)
            for k,v in w.items():
                if v[0]>EPS: bad+=1; print("VIOLATION",k,v)
                if k not in W or v[0]>W[k][0]: W[k]=v
        print("n",n,{k:(mp.nstr(v[0],4),str(v[2]),str(v[3]),v[4]) for k,v in W.items()},flush=True)
    print("violations",bad,"(n,Delta,theta) triples",combos,"each at every level in (0,1)")
    for mode in ("ctrl_BL","ctrl_TL"):
        r=max((run(n,D,[abs(D)+(1-abs(D))*F(k,10) for k in range(11)],mode)[k]+(k,) for n in (3,5) for D in (F(1,4),F(-1,4)) for k in ("U","G")),key=lambda t:t[0])
        print("negative control",mode,mp.nstr(r[0],5),*map(str,r[1:]))

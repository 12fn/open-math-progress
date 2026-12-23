"""Referee: where the ansatz stops.  At x=1 necessarily kappa=0, mu=omega^2 (linear centre mode at E+), so only R is free.
Exact test of emptiness: conditions H>=bR^2 and H>=b^2p^2 with H,p affine in R."""
import sys
from fractions import Fraction as F
from sympy import *
from polys import *
def at(B,S,xx=1,kap=0,muf=1):
    B,S=Rational(B),Rational(S); N=S-B-1; QH=(S+1)*(S+B+1)/N; o=2*S*B*(S+1)/N; sub={s:S,b:B,q:QH*xx,k:kap,mu:o*muf}
    so=solve([expand(E1.subs(P,p*q).subs(sub)),expand(E3.subs(P,p*q).subs(sub))],[H,p],dict=True)[0]; return so[H],so[p],B
def window(B,S):
    h,pp,B=at(B,S); f1=Poly(h-B*R**2,R); f2=Poly(expand(h-B**2*pp**2),R)
    a=sorted(real_roots(f1)) ; c=sorted(real_roots(f2)); 
    if len(a)<2 or len(c)<2: return None
    lo=max(a[0],c[0]); hi=min(a[-1],c[-1]); return lo,hi,pp.subs(R,(lo+hi)/2)
for B in ('1/10','1/3','1','8/3','4','10','40','100','500'):
    B=Rational(B); lo_,hi_=Rational(3,2),Rational(30)
    ok=lambda C:(lambda w:w is not None and bool(w[0]<w[1]))(window(B,C*(B+1)))
    for _ in range(18):
        mid=(lo_+hi_)/2
        if ok(mid): lo_=mid
        else: hi_=mid
    w=window(B,lo_*(B+1)); print('beta=%s  C*=%.4f  sigma*=%.4f  R*=%.4f p*=%.4f'%(B,float(lo_),float(lo_*(B+1)),float(w[0]),float(w[2])),flush=True)
w=window(Rational(8,3),61); print('beta=8/3 sigma=61 exact window empty:',w is None or bool(w[0]>w[1]),[N(t) for t in w] if w else '')
w=window(Rational(8,3),60); print('beta=8/3 sigma=60 window nonempty:',bool(w[0]<w[1]),[N(t) for t in w])
# large-beta limit of C*
for B in (10**5,10**7,10**9):
    lo_,hi_=Rational(2),Rational(3)
    for _ in range(18):
        mid=(lo_+hi_)/2; w=window(B,mid*(B+1))
        if w and w[0]<w[1]: lo_=mid
        else: hi_=mid
    print('beta=%g C*=%.5f'%(B,float(lo_)))

"""Certified lower bounds for formula (7), F(n,alpha)=0.075 ln n+0.7 z_alpha+1, z_alpha the upper normal quantile.
Q(z)=1/2-phi(z)*sum_k z^(2k+1)/(1*3*...*(2k+1)) (positive series, geometric tail), all in mpmath interval arithmetic."""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from mpmath import iv, mp
if not __debug__: sys.exit("run without -O")
iv.prec=120; mp.prec=120
def ivf(x): x=Fr(x); return iv.mpf(x.numerator)/iv.mpf(x.denominator)
def Qiv(z):
    """interval containing the upper normal tail at the rational z, 0<=z<=9"""
    z=Fr(z); assert 0<=z<=9
    x=ivf(z); term=x; s=x; k=0
    while True:
        k+=1; term=term*x*x/(2*k+1); s+=term
        if k>z*z+10 and term.b<mp.mpf(2)**-130: break
    tail=term.b*2        # later ratios are z^2/(2k+3)<1/2
    s=s+iv.mpf([0,tail])
    return iv.mpf(1)/2-iv.exp(-x*x/2)/iv.sqrt(2*iv.pi)*s
@lru_cache(None)
def zlow(al,den=10**8):
    """rational z>=0 with Q(z)>=alpha certified (so z<=z_alpha)"""
    al=Fr(al); assert 0<al<=Fr(1,2)
    if al==Fr(1,2): return Fr(0)
    z=Fr(int(mp.sqrt(2)*mp.erfinv(1-2*mp.mpf(al.numerator)/al.denominator)*den)-1,den)
    if z<0: z=Fr(0)
    if z>0: assert Qiv(z).a>=ivf(al).b
    return z
@lru_cache(None)
def lnlow(n): return iv.ln(iv.mpf(n))
def Flow(n,al):
    """integer p with p/10^6<=F(n,alpha)"""
    v=(ivf(Fr(3,40))*lnlow(n)+ivf(Fr(7,10)*zlow(al))+1)*10**6
    return int(mp.floor(v.a))

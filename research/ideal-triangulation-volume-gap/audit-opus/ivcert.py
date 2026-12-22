"""Rigorous interval re-check (mpmath.iv only) of (a) every multiplier logged by
starsearch.py, (b) every entry of the authors' supports.json, own formulas."""
import json,sys
from itertools import product
from functools import lru_cache
from mpmath import iv, mp
iv.dps=30; pi=iv.pi
from fractions import Fraction
import sympy
B=[abs(sympy.bernoulli(2*k)) for k in range(1,41)]
import math
# Lob(t)= t(1-log 2t) + sum_{k>=1} |B_2k| 4^k t^(2k+1) / (2k (2k+1)!) ... for 0<t<=pi/2
C=[Fraction(int(b.p)*4**k*1,int(b.q)*2*k*math.factorial(2*k+1)) for k,b in enumerate(B,1)]
C=[iv.mpf(c.numerator)/c.denominator for c in C]
def lob0(t):
    s=t*(1-iv.log(2*t)); y=t
    for c in C: y=y*t*t; s+=c*y
    # coefficients: c_k t^(2k) = zeta(2k)(t/pi)^(2k)/(k(2k+1)) <= 2*(1/4)^k/(k(2k+1)); tail k>40
    return s+t*iv.mpf([0,1])*2*iv.mpf(4)**-41
def lob(t):
    if t.b<=pi.a/2: return lob0(t)
    assert t.a>pi.b/3 
    # duplication free: Lob(t) = -Lob(pi-t)  for t>=pi/2 ; near pi/2 use the series, valid for t<pi (radius pi) only with tail; so split
    if t.a>=pi.b/2: return -lob0(pi-t)
    # straddles pi/2: Lob decreasing there -> hull
    lo=-lob0(pi-iv.mpf(t.b)) if t.b>pi.b/2 else lob0(iv.mpf(t.b)); hi=lob0(iv.mpf(t.a))
    return iv.mpf([lo.a,hi.b])
v3=3*lob(pi/3)
def acos(x):
    # acos via atan2-type: mpmath.iv lacks acos; theta = 2 atan( sqrt((1-x)/(1+x)) )
    r=iv.sqrt((1-x)/(1+x)); return 2*atan(r)
def atan(r):
    # monotone: enclose endpoints by mp with verification through iv.tan-free bracket
    def one(z,s):
        mp.dps=35; g=mp.atan(mp.mpf(z)); g=g*(1+s*mp.mpf(10)**-27)
        G=iv.mpf(g); T=iv.sin(G)/iv.cos(G)
        assert (T.b<=z) if s<0 else (T.a>=z); return G
    lo=one(r.a,-1); hi=one(r.b,1); return iv.mpf([lo.a,hi.b])
@lru_cache(None)
def K(w,den):
    w=sorted(w); w=[x-w[0] for x in w]
    if w[2]==0: return iv.mpf(0)
    h=[iv.mpf(x)/den for x in w]; s=[iv.exp(x) for x in h]
    if not s[2].b<(s[0]+s[1]).a:
        assert s[2].a>(s[0]+s[1]).b; return h[2]*pi*2/3-h[1]*pi/3-v3
    a=[acos((s[i-1]**2+s[i-2]**2-s[i]**2)/(2*s[i-1]*s[i-2])) for i in range(3)]
    return sum(lob(x) for x in a)+sum(x*(y-pi/3) for x,y in zip(h,a))-v3
@lru_cache(None)
def cap(q,den):
    if q==0: return iv.mpf(0)
    return max((K(tuple(sorted(-q*x for x in r)),den).b/sum(r) for r in product(range(3),repeat=3) if sum(r)))
T=iv.mpf(78)/1000
def bound(rows,rhs,y,den,remain=0):
    """rows: per tet, 3 lists of multiplicities per selected edge; rhs in pi/3 units"""
    s=iv.mpf(sum(a*b for a,b in zip(rhs,y)))/den*pi/3
    for r in rows: s-=K(tuple(sorted(sum(a*b for a,b in zip(z,y)) for z in r)),den)
    if remain: assert y[1]<=0; s-=remain*cap(-y[1],den)
    return s
print('v3',v3); worst=9
if __name__=='__main__':
    sl={(0,1):0,(2,3):0,(0,2):1,(1,3):1,(0,3):2,(1,2):2}
    for n,rem,cols,y in json.load(open(sys.argv[1])):
        rows=[[[0]*len(cols) for _ in range(3)] for _ in range(n)]
        for k,o in enumerate(cols):
            for t,e in o: rows[t][sl[tuple(e)]][k]+=1
        assert len(cols[0])==5 and len(cols[1])==7-rem
        b=bound(rows,[1,-1]+[0]*(len(cols)-2),y,10**5,rem); assert b.a>T.b,b; worst=min(worst,b.a)
    print('starsearch multipliers verified; weakest',float(worst))
    simple,full=json.load(open('../supports.json')); w=9
    for k,(i,j) in simple.items():
        rows=[[[int(p[0]),int(p[1])] for p in (r[0:2],r[2:4],r[4:6])] for r in k.split('.')]
        assert sum(p[0] for r in rows for p in r)==5
        rem=7-sum(p[1] for r in rows for p in r)
        b=bound(rows,[1,-1],[i,-j],100,rem); assert b.a>T.b,(k,b); w=min(w,b.a)
    print('simple supports',len(simple),'weakest',float(w)); w=9
    for k,y in full.items():
        R=json.loads(k); c=[sum(z[e] for r in R for z in r) for e in range(len(y))]
        assert c[0]==5 and c[-1]==7 and all(x==6 for x in c[1:-1])
        b=bound(R,[1]+[0]*(len(y)-2)+[-1],y,10**6); assert b.a>T.b,(k,b); w=min(w,b.a)
    print('full supports',len(full),'weakest',float(w))

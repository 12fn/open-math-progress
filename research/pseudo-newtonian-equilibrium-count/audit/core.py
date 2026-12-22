# referee's solver: exact axial counts (own Sturm over Q, polynomials built from the raw force), off-axis by distances
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps=50
def pmul(p,q):
    r=[Fr(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q): r[i+j]+=a*b
    return r
def padd(*ps):
    r=[Fr(0)]*max(map(len,ps))
    for p in ps:
        for i,a in enumerate(p): r[i]+=a
    return r
def sc(c,p): return [c*a for a in p]
def pw(p,n):
    r=[Fr(1)]
    for _ in range(n): r=pmul(r,p)
    return r
def axpoly(m,q,sa,sm):
    """numerator of x - sum M s/r^2 + q sum M^3 s/r^4 in x"""
    a=1-m; A=[m,Fr(1)]; B=[-a,Fr(1)]
    A2,A4,B2,B4=pw(A,2),pw(A,4),pw(B,2),pw(B,4)
    return padd(pmul([Fr(0),Fr(1)],pmul(A4,B4)),sc(-a*sa,pmul(A2,B4)),sc(q*a**3*sa,B4),sc(-m*sm,pmul(B2,A4)),sc(q*m**3*sm,A4))
def trim(p):
    while p and p[-1]==0: p=p[:-1]
    return p
def rem(p,d):
    p=list(p)
    while len(p)>=len(d):
        c=p[-1]/d[-1]; k=len(p)-len(d)
        for i in range(len(d)): p[k+i]-=c*d[i]
        p.pop()
    return trim(p)
def norm(p):
    s=abs(p[-1]); return [c/s for c in p]
def sturm(p):
    p=trim(p); S=[norm(p),norm([i*c for i,c in enumerate(p)][1:])]
    while len(S[-1])>1:
        r=rem(S[-2],S[-1])
        if not r: break
        S.append(norm(sc(-1,r)))
    return S
def ev(p,x):
    r=Fr(0)
    for c in reversed(p): r=r*x+c
    return r
def var(S,x):
    if x=='+': v=[p[-1] for p in S]
    elif x=='-': v=[p[-1]*(-1)**(len(p)-1) for p in S]
    else: v=[ev(p,x) for p in S]
    v=[c for c in v if c]; return sum((a>0)!=(b>0) for a,b in zip(v,v[1:]))
def axis(m,q):
    """exact distinct counts (left, interior, right)"""
    a=1-m; out=[]
    for sa,sm,lo,hi in((-1,-1,'-',-m),(1,-1,-m,a),(1,1,a,'+')):
        S=sturm(axpoly(m,q,sa,sm)); out.append(var(S,lo)-var(S,hi))
    return tuple(out)
c=mp.mpf(2)/5; c=mp.cbrt(c); H=3*c**2/5
def h(r): return r*r*(1-r**3)
def radii(lev):
    lev=mp.mpf(lev.numerator)/lev.denominator if isinstance(lev,Fr) else mp.mpf(lev)
    if lev>H: return []
    if lev==0: return [mp.mpf(1)]
    def bis(lo,hi,up):
        for _ in range(180):
            mid=(lo+hi)/2
            if (h(mid)<lev)==up: lo=mid
            else: hi=mid
        return (lo+hi)/2
    return [bis(mp.mpf(0),c,True),bis(c,mp.mpf(1),False)]
def K(m,q):
    ra,rm=radii(q*(1-m)**2),radii(q*m*m)
    return sum(r+s>1 for r in ra for s in rm)
def count(m,q): return sum(axis(m,q))+2*K(m,q)
def E(d,u): return (d/u**2-u-(1-d)*(1-1/(1+u)**2))/(d**3/u**4+(1-d)**3/(1+u)**4)
def J(m,t):
    a=1-m;s=1-t; return (a/t**2-m/s**2+m-t)/(a**3/t**4-m**3/s**4)
def gmax(f,lo,hi,n=400):
    # grid + golden section, no uniqueness assumption beyond grid
    xs=[lo+(hi-lo)*mp.mpf(i)/n for i in range(1,n)]; fs=[f(x) for x in xs]; i=max(range(len(fs)),key=fs.__getitem__)
    l,r=max(lo,xs[i]-(hi-lo)/n),min(hi,xs[i]+(hi-lo)/n); g=(mp.sqrt(5)-1)/2
    x1,x2=r-g*(r-l),l+g*(r-l); f1,f2=f(x1),f(x2)
    for _ in range(105):
        if f1<f2: l,x1,f1=x1,x2,f2; x2=l+g*(r-l); f2=f(x2)
        else: r,x2,f2=x2,x1,f1; x1=r-g*(r-l); f1=f(x1)
    x=(l+r)/2; return f(x),x
def curves(m):
    mm=mp.mpf(m.numerator)/m.denominator; k=mp.sqrt((1-mm)/mm)
    I=gmax(lambda t:J(mm,t),mp.mpf(0),k/(1+k)) if m!=Fr(1,2) else (mp.mpf(17)/32,mp.mpf(1)/2)
    return I,gmax(lambda u:E(1-mm,u),mp.mpf(0),mp.mpf(1)),gmax(lambda u:E(mm,u),mp.mpf(0),mp.mpf(1))

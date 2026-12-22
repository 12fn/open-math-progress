"""Referee code. (1) author's heights.py against independent 50-digit roots. (2) paper Table 1.
(3) g=0 WITH a centre bar at H_*: sign of the reduced fourth-order coefficient (unreviewed extension)."""
import sys, re, random
sys.path.insert(0,'..'); sys.dont_write_bytecode=True
import heights
from fractions import Fraction as F
from mpmath import mp, mpf, polyroots, sin, pi, sqrt
from math import gcd
mp.dps=50
def ends(n,v,g):
    a=sin(pi*v/n)**2;b=sin(pi*(n//2)/n)**2;d=1-a; g=mpf(g)
    if g==0:
        h=sqrt(d)*sqrt((sqrt(1+b*(b/a-1))-1)/b); return [h] if h>1e-20 else []
    s=mp.sign(g);U=d/g**2
    r=polyroots([a*b,0,4*a*d-b+2*a*U,2*s*(b*d-a)*U,d*(b-4*a*d)-(b-a)*U*U,2*s*d*(2*a-b)*U,(b-a)*U*U],maxsteps=500,extraprec=400)
    return sorted((x.real-s)*abs(g) for x in r if abs(x.imag)<1e-30 and x.real>1+mpf(10)**-25)
random.seed(4); bad=0;N=0
for k in range(150):
    n=random.randint(3,24); v=random.choice([w for w in range(1,n//2+1) if gcd(n,w)==1]); g=F(random.randint(-150,150),random.choice([97,100,211]))
    out=heights.solve(n,v,g); br=[(mpf(m[0]),mpf(m[1])) for m in (re.findall(r'^([\d.]+) < H\d+ < ([\d.]+)',l)[0] for l in out if re.match(r'^[\d.]+ < H',l))]
    e=ends(n,v,mpf(g.numerator)/g.denominator); N+=1
    if len(e)!=len(br) or any(not(l<x<u) for x,(l,u) in zip(e,br)): bad+=1; print('BAD',n,v,g,e,br)
print('heights.py random inputs',N,'bad',bad)
print('n=4 g=-.21',[mp.nstr(x,12) for x in ends(4,1,mpf('-.21'))]); print('n=64',[mp.nstr(x,12) for x in ends(64,1,1/sqrt(2))])
T={(4,1):.46,(5,1):.65,(6,1):.87,(7,1):1.02,(8,1):1.18,(9,1):1.30,(10,1):1.43,(7,2):.32,(9,2):.57,(8,3):.11,(10,3):.29}
print('paper Table 1 minus H_*:',{k:mp.nstr(t-ends(*k,0)[0],2) for k,t in T.items()})
from flex_full import data, wave, closure
def bar(n,v):
    s,c,a,b,H=data(n,v); X,Y,x,M=wave(n,v,H); W=X+Y; t=mpf('1e-8'); mp.dps=90
    # recompute at higher precision
    s,c,a,b,H=data(n,v); X,Y,x,M=wave(n,v,H); W=X+Y
    f=lambda y: c*closure(n,v,H,[p+t*q for p,q in zip(W[:n],y[:n])],[p+t*q for p,q in zip(W[n:],y[n:])],t,mpf(0))/n/t**4
    N=2*n; e=lambda i:[mpf(1) if j==i else mpf(0) for j in range(N)]; f0=f([mpf(0)]*N)
    fi=[f(e(i)) for i in range(N)]; fm=[f([-z for z in e(i)]) for i in range(N)]
    g=mp.matrix([(p-q)/2 for p,q in zip(fi,fm)]); Hs=mp.matrix(N,N)
    for i in range(N):
        Hs[i,i]=fi[i]+fm[i]-2*f0
        for j in range(i): 
            y=e(i);y[j]=mpf(1); Hs[i,j]=Hs[j,i]=f(y)-fi[i]-fi[j]+f0
    ev,Q=mp.eigsy(Hs); top=f0; nul=0; leak=mpf(0)
    for k in range(N):
        gk=sum(Q[i,k]*g[i] for i in range(N))
        if abs(ev[k])<mpf('1e-5'): nul+=1; leak=max(leak,abs(gk))
        else: assert ev[k]<0; top-=gk**2/(2*ev[k])
    mp.dps=60
    return top,f0,nul,leak,x
print('centre bar, g=0, H=H_*: reduced quartic coefficient (positive: flexes, negative: rigid)')
for n in range(4,13):
    for v in range(1,n//2+1):
        if gcd(n,v)==1 and 2*v!=n-1:
            r=bar(n,v); print(n,v,'x=%s'%mp.nstr(r[4],4),'no-response',mp.nstr(r[1],6),'reduced',mp.nstr(r[0],8),'null dim',r[2],'gradient on null',mp.nstr(r[3],2),flush=True)

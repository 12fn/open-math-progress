import mpmath as mp; mp.mp.dps=45
from math import comb,factorial
def f(n,x):
    y=(1-x)/n; return x*x/(x*x+n*y*y)-x*x*sum(factorial(k+1)*comb(n,k)*y**k for k in range(n+1))
P=[("0.6966599465951643196","0.06084679923181354776"),("0.5820110139097399105","0.08429419234614604446"),("0.5160030571683498864","0.09766297359542326758"),("0.4710812367633940106","0.10661363736945495196"),("0.4376598564845561514","0.11316011048732238932"),("0.4113811479448445739","0.11822473613430355437"),("0.3899258770101118464","0.12229838762442936532"),("0.3719239304877958135","0.12566994796517442344"),("0.3565033913388721410","0.12852218802677888163")]
for n,(a,b) in enumerate(P,1):
    # count critical points on fine grid of (0,1) in x of numerator sign of derivative
    g=lambda x:mp.diff(lambda z:f(n,z),x)
    x=mp.findroot(g,mp.mpf(a)); N=400; pts=[mp.mpf(i)/N for i in range(1,N)]
    vals=[f(n,t) for t in pts]; ch=sum(1 for i in range(1,N-2) if (vals[i]-vals[i-1])*(vals[i+1]-vals[i])<0)
    print(n,mp.nstr(x,19),mp.nstr(f(n,x),19),"dx",mp.nstr(x-mp.mpf(a),3),"dD",mp.nstr(f(n,x)-mp.mpf(b),3),"turning pts",ch); assert abs(x-mp.mpf(a))<1e-18 and abs(f(n,x)-mp.mpf(b))<1e-18 and ch==2
l=lambda c:c*c/(1+c*c)-mp.quad(lambda t:c*c*t*mp.exp(-c*t-t*t/2),[0,1,2,4,8,16])
c=mp.findroot(lambda c:mp.diff(l,c),1.514); print("socks",mp.nstr(c,25),mp.nstr(l(c),30))
s=lambda c:c*c/(1+c*c)-mp.quad(lambda t:2*c*(mp.exp(-c*t)-mp.exp(-2*c*t))*mp.exp(-t*t),[0,1,2,4,8,12])
c=mp.findroot(lambda c:mp.diff(s,c),1.5622); print("shoes",mp.nstr(c,25),mp.nstr(s(c),30))

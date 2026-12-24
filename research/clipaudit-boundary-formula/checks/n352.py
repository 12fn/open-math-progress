"""n=352 exactly: formula (7) holds for all alpha iff R_n(b0)<=Q((b0-1-0.075 ln n)/0.7) at every attainable value b0=s/sqrt t. Rational arithmetic for R_n (integers), mpmath 50 digits for Q. Also run for 350 and 354 as controls."""
import math
from mpmath import mp
if not __debug__: raise SystemExit("run without -O")
mp.dps=50; Q=lambda z:mp.erfc(z/mp.sqrt(2))/2
def R(n,s0,t0):
    """P(S_t/sqrt t>=s0/sqrt t0 for some t), tie, exact path counting"""
    h=n//2; v={0:1}; hit=0            # v[a]=number of paths with a ups; stopped paths are completed in C(n-t,h-a) ways
    for t in range(1,n+1):
        w={}
        for a,c in v.items():
            for a2 in (a,a+1):
                if a2<=h and t-a2<=h: w[a2]=w.get(a2,0)+c
        v={}
        for a,c in w.items():
            s=2*a-t
            if s>0 and s*s*t0>=s0*s0*t: hit+=c*math.comb(n-t,h-a)
            else: v[a]=c
    return mp.mpf(hit)/math.comb(n,h)
from progB import riskB
WANT={350:(51,77,'0.983440444'),352:(51,77,'1.001829557'),354:(100,250,'1.021500125')}
for n in (350,352,354):
    worst=None
    at={}
    for t in range(1,n+1):
        for s in range(1,min(t,n-t)+1):
            if (s-t)%2==0:
                g=math.gcd(s*s,t); at[s*s//g,t//g]=(s,t)
    c=[]
    for (x,y),(s,t) in at.items():
        b=mp.sqrt(mp.mpf(x)/y)
        if not 5<b<8: continue      # the search window; n=350 is covered completely by allalpha.py
        r=riskB(n,0,int(b*10**6),40.)[1]; c.append((r/Q((b-1-mp.mpf(75)/1000*mp.log(n))/mp.mpf('0.7')),s,t))
    c.sort(reverse=True)
    for i,(q,s,t) in enumerate(c[:2]):
        e=R(n,s,t)/Q((s/mp.sqrt(t)-1-mp.mpf(75)/1000*mp.log(n))/mp.mpf('0.7')); print(n,'value s/sqrt t: s=%d t=%d'%(s,t),'risk/alpha (B upper) %.9f, exact %s'%(q,mp.nstr(e,15)))
        assert abs(q-e)<1e-8
        if i==0: assert (s,t,'%.9f'%e)==WANT[n]
print('ALL OK')

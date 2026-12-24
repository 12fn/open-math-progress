"""Exact integer proof that formula (7) fails: counts arrangements of h A's and h B's with max S_t/sqrt t > F(n,alpha). No floating point in the count."""
import sys, math
from fractions import Fraction as Fr
from ranges import Fup
if not __debug__: sys.exit("run without -O")
def count(n,p):
    h=n//2; tot=0; w={0:1}; C=math.comb        # w[a]= number of prefixes with a ups, not yet stopped
    rowtop=None
    v=[0]*(h+2); v[0]=1; lo=0; hi=0
    for t in range(1,n+1):
        nh=min(hi+1,h); 
        for a in range(nh,lo-1,-1): v[a]=v[a]*(1 if t-a<=h and a<=hi else 0)+(v[a-1] if a>lo or (a>0 and lo>0) else 0)
        lo=max(0,t-h); 
        if lo>0: v[lo-1]=0
        hi=nh
        while hi>=lo and 2*hi-t>0 and (2*hi-t)**2*10**12>=p*p*t:
            tot+=v[hi]*C(n-t,h-hi); v[hi]=0; hi-=1
        if hi<lo: break
    return tot,C(n,h)
def brute(n,p):
    from itertools import combinations
    k=0
    for c in combinations(range(n),n//2):
        s=0; c=set(c)
        for t in range(1,n+1):
            s+=1 if t-1 in c else -1
            if s>0 and s*s*10**12>=p*p*t: k+=1; break
    return k
if __name__=='__main__':
    for n in (6,8,10,12):
        for p in (10**6,1200000,1500000,1700000,2100000): assert count(n,p)[0]==brute(n,p),(n,p)
    for n,al in ((1000,Fr(1,100000)),(3000,Fr(1,500)),(3000,Fr(1,1000))):
        p=-(-Fup(n,al)//1000); a,b=count(n,p); r=Fr(a,b); assert r>al
        print('n=%d alpha=%s: exact risk at threshold %d/10^6 > F is %.9f = %.4f alpha > alpha'%(n,al,p,float(r),float(r/al)),flush=True)
        assert '%.4f'%(r/al)=={(1000,100000):'1.5914',(3000,500):'1.0272',(3000,1000):'1.1468'}[n,al.denominator]
    print('ALL OK')

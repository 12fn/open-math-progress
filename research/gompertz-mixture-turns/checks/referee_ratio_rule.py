"""Theorem A: ratios LP/LQ for signed P and discrete Q, support starting below, at and above 0. 60-digit arithmetic.
Written by the referee session; the assertions were added for this page."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv) > 1: sys.exit("this program takes no arguments")
import mpmath as mp, random, sys
mp.mp.dps=60; rnd=random.Random(5)
def pat(v):
    s=[]
    for a,b in zip(v,v[1:]):
        if abs(b-a)>mp.mpf(10)**-45:
            d=1 if b>a else -1
            if not s or s[-1]!=d: s.append(d)
    return s
bad=0;hist={}
for tr in range(1500):
    n=rnd.randint(2,5); c=rnd.choice([-3,0,2]); xs=[c]+sorted(rnd.sample([c+k*rnd.choice([1,1,1]) for k in range(1,25)],n-1))
    if tr%2: xs=[mp.mpf(8)**i+c-1 for i in range(n)]
    q=[10**rnd.uniform(-2,2) for _ in xs]; p=[rnd.uniform(-5,5)*(b if rnd.random()<.7 else 1) for b in q]
    r=[];P=Q=0
    for a,b in zip(p,q): P+=a;Q+=b;r.append(mp.mpf(P)/Q)
    zs=[mp.mpf(10)**(mp.mpf(k)/20) for k in range(-90,45)]
    f=[]
    for z in zs:
        e=[mp.exp(-z*x) for x in xs]; f.append(sum(a*b for a,b in zip(p,e))/sum(a*b for a,b in zip(q,e)))
    assert all(mp.isfinite(x) for x in f+r), "a value is not a number"
    s=pat(f); r=pat(r)
    bad+= s.count(-1)>r.count(1) or s.count(1)>r.count(-1) or len(s)>len(r); k=(len(r)-1,len(s)-1); hist[k]=hist.get(k,0)+1
print('Theorem A trials 1500 violations (signed and unsigned)',bad); print('(T of step ratio, T of LP/LQ):count',dict(sorted(hist.items())))
# f_N/g_N at y=N/z equals the truncated quotient, and converges
xs=[2,3,7];p=[1,-4,5];q=[2,1,3];z=mp.mpf('0.7')
L=sum(a*mp.exp(-z*x) for a,x in zip(p,xs))/sum(a*mp.exp(-z*x) for a,x in zip(q,xs))
for N in (10,100,1000,10000):
    y=N/z; A=sum(a*max(y-x,0)**N for a,x in zip(p,xs))/sum(a*max(y-x,0)**N for a,x in zip(q,xs))
    B=sum(a*max(1-x*z/N,0)**N for a,x in zip(p,xs))/sum(a*max(1-x*z/N,0)**N for a,x in zip(q,xs)); print(N,mp.nstr(A-B,3),mp.nstr(B-L,5)); assert abs(A-B)<mp.mpf(10)**-50 and abs(B-L)*N<1, "limit in N"
assert bad == 0 and sum(hist.values()) == 1500, "Theorem A"
assert all(b <= a for a, b in hist) and hist[3, 3] == 14, "Theorem A: table of turns"
print("referee_ratio_rule: PASSED")

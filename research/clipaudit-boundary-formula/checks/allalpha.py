"""Program A, formula (7) on ALL alpha in (0,1/2] for small n: staircase down to risk 0. usage: allalpha.py 2 420"""
import sys
from stairG import dp,upr
from stair import Flow
import normcert
from fractions import Fraction as Fr
from normcert import iv,mp,ivf,Qiv,zlow,lnlow
def tailb(z):
    """interval containing Q(z) for z>=6: phi(z)/z*(1-1/z^2+3/z^4-15/z^6 .. +105/z^8) (alternating asymptotic series: consecutive partial sums bracket Q)"""
    x=ivf(z); w=1/(x*x); f=iv.exp(-x*x/2)/iv.sqrt(2*iv.pi)/x
    a=f*(1-w+3*w*w-15*w**3); b=a+f*105*w**4; return a.a,b.b
def zbig(al,up):
    """rational z with Q(z)>=alpha (up=False) or <=alpha (up=True), alpha<1e-9"""
    t=mp.log(mp.mpf(al.numerator)/al.denominator); z=mp.sqrt(-2*t)
    for _ in range(60): z=z-(mp.log(mp.erfc(z/mp.sqrt(2))/2)-t)/(-z-1/z)
    e=Fr(1,10**9)
    while True:
        q=Fr(int(z*10**12),10**12)+(e if up else -e); a,b=tailb(q)
        if (b<=ivf(al).a if up else a>=ivf(al).b): return q
        e*=2; assert e<Fr(1,100)
def Fl(n,al,k=10**6):
    z=zlow(al) if al>Fr(1,10**9) else zbig(al,False)
    return int(mp.floor(((ivf(Fr(3,40))*lnlow(n)+ivf(Fr(7,10)*z)+1)*k).a))
def chain(ns):
    """returns set of n where the formula holds for all alpha>0, dict of failures"""
    st={n:Fr(1,2) for n in ns}; ok=[]; bad={}
    while st:
        L=list(st); rs=dp([(n,n%2,Fl(n,st[n])) for n in L])
        for n,r in zip(L,rs):
            a=upr(r)
            if a>=st[n]: bad[n]=float(st[n]); del st[n]
            elif a==0: ok.append(n); del st[n]
            else: st[n]=a
    return ok,bad
if __name__=='__main__':
    a,b=map(int,sys.argv[1:3]); ok,bad=chain(range(a,b))
    print('holds for all alpha:',ok[:3],'...',sorted(ok)[-6:]); print('failing:',sorted(bad.items())[:10])
    want=[n for n in range(a,b) if n==3 or n>(350,333)[n%2]]; assert sorted(bad)==want and sorted(ok)==[n for n in range(a,b) if n not in want]
    print('no staircase for',len(bad),'n: n=3, even n>350, odd n>333'); print('ALL OK')

"""Second program for the first/last failing n at alpha=1/500, 1/1000 (all n>=100): program B + mpmath; thresholds in 1e-9 units.
Fails at the eight end points; holds in [100,first) and (last,5.3e6] by blocks (F at lo, risk at hi, halved until it works); n>5e6: free-walk table freeB.txt, Lemma 5, then the closed end b>=4.5. usage: NPROC"""
import sys
from multiprocessing import Pool
from fractions import Fraction as Fr
from mpmath import mp
from progB import riskB
from files import data,num
if not __debug__: sys.exit("run without -O")
mp.dps=40; Q=lambda z:mp.erfc(z/mp.sqrt(2))/2
def zq(a): return mp.findroot(lambda z:mp.log(Q(z))-mp.log(mp.mpf(1)/a),3)
F=lambda n,z:mp.mpf(75)/1000*mp.log(n)+mp.mpf(7)/10*z+1
def holds(x):
    a,z,e,lo,hi=x; return x,riskB(hi,e,int(mp.floor(F(lo,z)*10**9)),7.5,10**9)[1]<=1/a*(1-1e-14)
def fails(x): a,z,n=x; return x,riskB(n,n%2,int(mp.ceil(F(n,z)*10**9)),7.5,10**9)[0]>1/a*(1+1e-14)
if __name__=='__main__':
    D={500:((2352,77488),(2119,80743)),1000:((1400,210576),(1277,210575))}; Z={}
    for a in D: Z[a]=zq(a); assert abs(Q(Z[a])*a-1)<mp.mpf(10)**-30
    with Pool(int(sys.argv[1])) as P:
        for x,ok in P.imap_unordered(fails,[(a,Z[a],n) for a in D for c in D[a] for n in c]): assert ok,x
        print('fails at all eight end points',flush=True); J=[]; cnt=0
        for a in D:
            for e in (0,1):
                for lo,top in ((100+e,D[a][e][0]-2),(D[a][e][1]+2,5300000+e)):
                    while lo<=top: hi=min(top,int(lo*1.12)//2*2+e); J.append((a,Z[a],e,lo,max(lo,hi))); lo=J[-1][4]+2
        while J:
            N=[]
            for (a,z,e,lo,hi),ok in P.imap_unordered(holds,sorted(J,key=lambda x:-x[4])):
                if ok: cnt+=1; continue
                assert lo<hi,(a,lo); m=(lo+hi)//4*2+e; m=max(lo,m if m<hi else hi-2); N+=[(a,z,e,lo,m),(a,z,e,m+2,hi)]
            J=N; print('open blocks',len(J),flush=True)
    print('holds on',cnt,'blocks up to 5.3e6',flush=True)
    H=[mp.log(int(x)) for x in data('horizons.txt').read().split()]; T=[(mp.mpf(int(l.split()[0]))/10**6,num(l.split()[-1])) for l in data('freeB.txt')]
    for a in D:
        l=mp.log(5200000); w=0
        while True:
            b=mp.mpf(75)/1000*l+mp.mpf(7)/10*Z[a]+1
            if b>=4.5: break
            l2=l+mp.mpf('0.1'); d=l2-H[-1]; best=1
            for m in range(1,int(d*b/2)+3):
                L=d/m; X=mp.exp(-b*b/2*mp.sech(L/4)**2); Y=X*(1-Q(b*mp.tanh(L/4))); best=min(best,sum(min(X,Y+mp.mpf('1.12')*mp.exp(-(H[-1]+k*L)/2)) for k in range(m)))
            r=max(t for t in T if t[0]<=b)[1]+best; assert r*a<1-1e-6,(a,l,r); w=max(w,r*a); l=l2
        end=mp.mpf('0.0004')+(b*(l+mp.mpf('0.1')-H[-1])/4+1)*mp.exp(mp.mpf(1)/2-b*b/2); assert max(t for t in T if t[0]<=4.5)[1]<0.0004 and end*a<1
        print(a,'n>5.2e6: worst risk/alpha',mp.nstr(w,5),'closed end',mp.nstr(end*a,5))
    print('ALL OK')

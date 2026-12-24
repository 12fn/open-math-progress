"""Second program for formula G, n<=10^6: reads cert_G_*.txt and re-proves every line with progB (fair walk times g) and mpmath erfc.
Also checks: per block the alphas chain from 1/2 without gap until risk 0 or G>=11; the risks of the two programs agree; the blocks cover every n of the parity in [100,10^6]. usage: check_G.py [upto=N] NPROC files..."""
import sys
from fractions import Fraction as Fr
from collections import defaultdict
from multiprocessing import Pool
from mpmath import mp
from progB import riskB
from files import data,num,upto
if not __debug__: sys.exit("run without -O")
mp.dps=60
C=[mp.mpf(Fr(x).numerator)/Fr(x).denominator for x in data('gparams.txt').read().split()[:4]]
def z_(al):
    a=mp.mpf(al.numerator)/al.denominator
    if al==Fr(1,2): return mp.mpf(0)
    lo,hi=mp.mpf(0),mp.mpf(1)
    while mp.erfc(hi/mp.sqrt(2))/2>a: hi*=2
    for _ in range(70):
        m=(lo+hi)/2
        if mp.erfc(m/mp.sqrt(2))/2>a: lo=m
        else: hi=m
    return lo
def G(n,al): z=z_(al); return C[0]*mp.log(mp.log(n))+C[1]*z+C[2]*z*z+C[3]
def job(x):
    nlo,nhi,e,al,p,rA,a2,last=x
    if not mp.mpf(p)/10**6<=G(nlo,al)+mp.mpf(10)**-15: return x,'p>G'
    if last:   # no smaller alpha is certified: either crossing impossible (b^2>max S_t^2/t=(nhi+e)/2) or G>=11
        if a2==0: return (None,0) if 2*p*p>10**12*(nhi+e) and rA==0 else (x,'zero?')
        if G(nlo,a2)<11-mp.mpf(10)**-5: return x,'stops early'
    r=riskB(nhi,e,p,40. if nhi<=1000 else 14.5)[1]   # -40 sqrt t is below -t for t<=1000: nothing is given up
    if a2>0 and not Fr(r)<=a2: return x,'risk %r'%r
    if not abs(rA-r)<=1e-7*r+1e-40: return x,'A and B differ: %r %r'%(rA,r)      # 1e-40: mass given up below -14 sqrt t by A, -14.5 sqrt t by B
    if a2>=al: return x,'no progress'
    return None,float(Fr(r)/al)
if __name__=='__main__':
    TOP,arg=upto(sys.argv); ch=defaultdict(list)
    for f in arg[1:]:
        for l in data(f):
            a=l.split()
            if int(a[0])>TOP: continue
            ch[int(a[0]),int(a[1]),int(a[2])].append((Fr(a[3]),int(a[4]),num(a[5]),Fr(a[6])))
    jobs=[]
    for k,c in ch.items():
        assert c[0][0]==Fr(1,2) and all(x[3]==y[0] for x,y in zip(c,c[1:])),k
        jobs+=[k+(al,p,r,a2,i==len(c)-1) for i,(al,p,r,a2) in enumerate(c)]
    for e in (0,1):
        nx=100+e
        for lo,hi,_ in sorted(k for k in ch if k[2]==e): assert lo<=nx and (hi-lo)%2==0 and lo%2==e,(lo,nx); nx=max(nx,hi+2)
        assert nx>TOP,(e,nx); print('parity',e,'covered to',nx-2)
    jobs.sort(key=lambda j:-j[1]); bad=[]; w=0
    with Pool(int(arg[0])) as P:
        for x,m in P.imap_unordered(job,jobs,chunksize=4):
            if x: bad.append((x[:3],float(x[3]),m)); print('BAD',bad[-1],flush=True)
            else: w=max(w,m)
    print('blocks',len(ch),'lines',len(jobs),'worst B risk/alpha',w,'bad',len(bad)); assert not bad; print('ALL OK')

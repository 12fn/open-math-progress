from core import *
import collections,time
def T(v): return 2 if v>0 else 1 if v==0 else 0
def fr(x): return Fr(int(mp.floor(x*10**30)),10**30)
ms=[Fr(1,10**k) for k in(6,4,3)]+[Fr(1,200)]+[Fr(i,100) for i in range(1,50)]+[Fr(499,1000),Fr(4999,10000),Fr(499999,10**6),Fr(1,2)]
bad=0;hist=collections.Counter();per=collections.defaultdict(collections.Counter);n=0;t0=time.time()
rows=[]
for m in ms:
    (I,_),(L,_),(R,_)=curves(m); rows.append((m,I,L,R))
    assert (I<L<R) if m<Fr(1,2) else (I<L and abs(L-R)<1e-30),m
    qs={Fr(3,2)*Fr(i,40) for i in range(1,41)}|{Fr(1,10**k) for k in(2,3,4,6,9)}
    for cc in(I,L,R):
        for k in(3,6,12,20):
            for s in(-1,1):
                x=fr(cc)+s*Fr(1,10**k)
                if 0<x<=Fr(3,2): qs.add(x)
    for q in qs:
        C=axis(m,q); qq=mp.mpf(q.numerator)/q.denominator
        exp=(T(L-qq),1+T(I-qq),T(R-qq)); k=K(m,q); N=sum(C)+2*k; n+=1
        if C!=exp or N%2==0 or N>13: bad+=1; print('BAD',m,q,C,exp,N)
        hist[N]+=1
    # on the curves themselves
    if m<Fr(1,2):
        for name,cc,ax in(('I',I,6),('L',L,4),('R',R,2)):
            if cc<=1.5: per[name][ax+2*K(m,cc)]+=1
print('points',n,'bad',bad,'hist',dict(hist),'secs',round(time.time()-t0,1))
print('on-curve totals',{k:dict(v) for k,v in per.items()})
for r in rows[::6]+rows[-4:]: print(r[0],*[mp.nstr(x*2/3,12) for x in r[1:]])
print('eps=0 counts',{str(m):count(m,Fr(0)) for m in ms[::7]+[Fr(1,2)]})

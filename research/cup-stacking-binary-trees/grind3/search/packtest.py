from collections import Counter
from functools import lru_cache
from pathlib import Path
import glob
@lru_cache(None)
def wide(p,m):
    import verify
    D={}
    for f in sorted(Path('wide').glob(f'{p}_{m}_*_20.gz')):
        counts=verify.check(verify.read(f),p,m,-1)
        D[sum(counts.values())]=tuple(counts.get(i,0) for i in range(4))
    return D
def distrib(d,qs):
    # Allocate the upper packets fairly, larger capacities first
    for size,mul in sorted(qs.items(),reverse=True):
        n=sum(d.values())
        whole,r=divmod(mul,n)
        out=Counter()
        for u,v in sorted(d.items(),reverse=True):
            x=min(r,v)
            if x:out[u-size*(whole+1)]+=x
            if v>x:out[u-size*whole]+=v-x
            r-=x
        d=out
    return d
def cover(p,m,d):
    qq=15<<(m-3)
    mass=sum(x*v for x,v in d.items())
    assert mass%qq==0
    blocks=mass//qq
    a=wide(p,m)
    if not a or not d:return
    for mult in [0,1,-1,2,-2,3,-3]:
        dem=Counter()
        for x,v in d.items():
            k=max((x+p-1)//p,min(x//(p-3),(6*x+3*p-9+mult*x//p)//(6*p-9)))
            if x<=0 or k*(p-3)>x:return
            dem[k,p*k-x]+=v
        N=sum(k*v for (k,r),v in dem.items())
        k0,h=divmod(N,blocks)
        if k0 not in a or (h and k0+1 not in a):continue
        pop=tuple((blocks-h)*a[k0][i]+(h*a[k0+1][i] if h else 0) for i in range(4))
        A,B=pop[1:3]
        cap=0
        for (k,r),v in dem.items():
            x=int(r%3==1)
            y=int(r%3==2)
            A-=x*v; B-=y*v
            cap+=v*(min(r-x-2*y,3*k-r-2*x-y)//3)
        # each slot fits one (1,1), and two slots in a bin fit (3,0)/(0,3)
        if min(A,B)>=0 and cap>=min(A,B)+2*abs(A-B)//3+sum(d.values()):
            return [mult,k0,h]
def test(w,L,m=11,X=False,upper=None):
    H=1<<L;P=2*L;Q=15<<(m-3)
    T=15*H//16
    if not X:H=T
    if X==2:H=127*H//128
    k=(2*H+w-1)//(2*w-1)
    for i in range(10):
        # q number of blocks
        q=(k*(75+i*2)*15//100+Q//2)//Q*(Q//15)
        b=k-q
        if b<Q-1:continue
        result=[]
        for z in ([-1,1] if X==1 else [0]):
            n=k*w-H-z
            if n<b or k-n<b:break
            # x blocks (6,9), b-x (7,8)
            x=(n*(w-1)-15*(n-b)-b*8)%Q
            x+=Q*((b-x)//(2*Q))
            d1=Counter({w-1-15:n-b,w-1-9:x,w-1-8:b-x})
            d0=Counter({w-15:k-n-b,w-6:x,w-7:b-x})
            r=cover(P-1,m,+d1)
            if not r:break
            result.append(r)
            if X:
                d0=distrib(+d0,upper(L,z))
            r=cover(P,m,+d0)
            if not r:break
            result.append(r)
        else:return [L,m,k,q,result]

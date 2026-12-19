"""Independent check of a 48-safe state for n=2048*688650664411.
Pure Python, no inputs. Use Python 3 with assertions enabled.
The proof of the reductions is in the accompanying audit.
"""
from functools import cache
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise SystemExit('Run with Python assertions enabled')

def small_ratios(l):
    # Pull the tie X=Y back through 0..l-1 updates of two small
    # contents. A separate forced Y<-2Y, X<-X-Y comes first.
    forms={(1,-1)}
    ratios=set()
    for _ in range(l):
        more=set()
        for u,v in forms:
            if 2*v!=u:
                f=Fraction(-u,2*v-u)
                if 0<f<1:ratios.add(f)
            more.update(((2*u-v,v),(u,2*v-u),(2*u,v),(u,2*v)))
        forms=more
    return sorted(ratios)
ratios=[small_ratios(l) for l in range(9)]

@cache
def reachable(k,m,j,w):
    # Refinement of the simple valuation bound. Compress the
    # first run of x-doublings before the next pair step.
    J=1<<j
    if not 0<=w<=(1<<k)*(J-1):return False
    if not k or not j:return True
    T=1<<k
    for t in range(j+1):
        # t doublings at rank zero give T*b, 0<=b<2^t.
        # After a pair step the fixed first bit contributes
        # 2^(k-1)*bit to every remaining digit.
        d=1<<t
        Z=w-(m>>(k-1))*(T//2)*(J-d)
        if Z%min(d,T):continue
        lo=max(0,-(((T//2)*(J-d)-Z)//T))
        hi=min(d-1,Z//T)
        step=max(1,d//T)
        for b in range(lo+(Z//T-lo)%step,hi+1,step):
            if reachable(k-1,m%(T//2),j-t,(Z-b*T)//d):
                return True
    return False

def check(n,a,b,M):
    stats=Counter()
    def consider(y):
        if not 0<y<n-x:return
        for m in range(max(0,-((T*(x-a)+y-T*initial)//(n-x))),
                       min(T,(T*initial-y)//(n-x)+1)):
            w,r=divmod(T*initial-m*(n-x)-y,a)
            if r:continue
            assert 0<=w<=T*(J-1)
            stats['integral targets']+=1
            if w:
                s=(w&-w).bit_length()-1
                if s<min(j,k):
                    low=(m>>s)<<s
                    if not low*(J-2**s)<=w<=(low+2**s)*(J-2**s)+T*(2**s-1):
                        continue
            stats['refined']+=1
            assert not reachable(k,m,j,w),(k,m,j,w,y)

    for k in range(M+1):
        T=1<<k
        for j in range(M-k+1):
            J=1<<j
            x=a*J
            if x+2>n:continue
            l=M-k-j
            for initial in [b,n-a-b]:
                consider(x)
                if initial==b and (n-x)%2==0:consider((n-x)//2)
                if not l:continue
                if k>=9:
                    assert n>5*(1<<l)*x
                    if l>8:
                        # Check that even the relaxed interval misses (0,x).
                        assert max(0,-((T*(x-a)+x-1-T*initial)//(n-x)))>min(T-1,(T*initial-1)//(n-x))
                        continue
                    for f in ratios[l]:
                        if x%f.denominator==0:consider(x*f.numerator//f.denominator)
                else:
                    for m in range(max(0,-((T*(x-a)+x-1-T*initial)//(n-x))),
                                   min(T,(T*initial-1)//(n-x)+1)):
                        V=T*initial-m*(n-x)
                        low=max(1,V-T*(x-a))
                        high=min(V,x-1,n-x-1)
                        if low>high:continue
                        stats['early reversals']+=1
                        # Check separately by the forward interval search.
                        yield l,x,low,high,V%a,k,m,j,V
    print(n,a,b,n-a-b,'direct and k>=9 passed',stats,reachable.cache_info())
if __name__=='__main__':
    assert __debug__
    n=2048*688650664411
    rows=list(check(n,512,14874854351257,48))
    print('short-k count',len(rows),'max length',max(r[0] for r in rows))
    for l,x,low,high,r,*_ in rows:
        print(l,x,low,high,r)

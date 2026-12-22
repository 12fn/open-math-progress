from functools import lru_cache,cache
from math import comb,prod
from pathlib import Path
from random import Random
from collections import Counter
from itertools import combinations,product

table=[
[1,1,1,1,1,1,1],
[121,32,900,128,12100,512,184900],
[36,16,144,64,1024,256,6400],
[1,65,1,1,1,1,1],
[900,256,14161,4096,546121,65536,18688329],
[81,1056,400,128,3136,512,20736],
[1,4225,1,1,1,1,1]]
def F(m,n):
    return (m*n+max(m*(n%2),n*(m%2)))//2

def M(m,d):
    sizes=Counter(i%2 for i in range(3,m-1) if i not in (4,m-3))
    def pick(l,x):
        return comb(max(0,l+2-2*x),x)
    return sum(pick(sizes[0],i)*pick(sizes[1],d-i) for i in range(d+1))

def strict(a,b):
    return a+a*(a-1)//2*b*b-(a-1)*comb(b-1,2)

def even(a,r,b):
    if r==2:return 1,0
    if r==1:return (a*b+1)<<b,(a+1 if b==1 else 0)
    G=(4**b-4)//3
    H=((3*b-7)*4**b+16)//9
    return 4**b*strict(a,b)+a+1+2*a*G+(a-1)*H, (5*comb(a+1,2) if b==1 else 4*int(b==2 or a==1))

def formula(m,n):
    if m*n==1:return 1,6,4
    if min(m,n)==1:return m*n,3**(m*n),3**(m*n)-2**(m*n)
    if m==2:return 2*n,1,0
    a,r=divmod(m,3)
    b=n//2
    C=n*((2*m+2)//3)
    if n%2==0:
        P,E=even(a,r,b)
        return C,(P+E)**2, E*(2*P+E)
    if m==3:return 2*n+1,2*4**(b+1),0
    D=[a+r-2] if n>3 else range((m+1)//3)
    return C+2-r,sum(M(m,d)*2**((b+1)*(m-2-3*d)) for d in D),0

def raw():
    sizes=set()
    checked=Counter()
    for line in Path('raw.out').read_text().splitlines():
        m,n,skip,c,x,y,v=map(int,line.split())
        if skip<0:
            assert (c,x,y)==formula(m,n),(m,n,c,x,y,formula(m,n))
            if 2<=m<=8 and 2<=n<=8:assert x==table[m-2][n-2]
        else:assert c==F(m,n),(m,n,c,F(m,n))
        sizes.add((m,n))
        checked[m,n,skip]+=1
    assert sizes=={(i,j) for i in range(1,101) for j in range(1,100//i+1)}
    assert all(checked[i,j,p] for i,j in sizes for p in (-1,0,1))
    print('raw',len(sizes),'Table 1',sum(map(len,table)))

def subsets(x):
    s=x
    while True:
        yield s
        if not s:break
        s=(s-1)&x

def rows(n,heights):
    # Each colour independently. With no rooks/queens/kings we may optimise
    # ignoring bishop options. Do not impose ANY strip or pattern constraints.
    full=(1<<n)-1
    lanes=[sum(1<<i for i in range(p,n,2)) for p in (0,1)]
    def left(x):return x>>1
    def right(x):return x<<1&full
    def near(x):return left(x)|right(x)
    @cache
    def options(prev,available):
        # prev: row just placed. available removes all targets of forced
        # down-pawns in prev. Forced up-pawns cause no further restrictions.
        return tuple((cur, near(cur&near(prev)), cur.bit_count()) for cur in subsets(available))
    @cache
    def opt(k,p,prev,ban):
        # k rows to place, p parity of allowed columns now
        if not k:return 0
        return max(cost+opt(k-1,1-p,cur,new) for cur,new,cost in options(prev,lanes[p]&~ban))
    @cache
    def best(k,p,prev,ban):
        if not k:return (0,)
        mx=opt(k,p,prev,ban)
        return tuple(cur for cur,new,cost in options(prev,lanes[p]&~ban)
                     if cost+opt(k-1,1-p,cur,new)==mx)
    @cache
    def count(k,p,prev,above,l,r,bl,br):
        # above is the row before prev. l,r mark upper diagonals arriving
        # at prev from ANY occupied site, bl,br from bishops only.
        assert not prev&(bl|br)
        up=prev&near(above)
        tot=pawn=0
        for cur in best(k,p,prev,near(up)):
            if cur&(left(bl)|right(br)):continue
            free=prev&~(up|near(cur))
            cand=free&~(l|r)
            for bishop in subsets(cand):
                ways=1<<((free^bishop).bit_count())
                if k:
                    x,y=count(k-1,1-p,cur,prev,left(l|prev),right(r|prev),
                              left(bl|bishop),right(br|bishop))
                else:x=y=1
                tot+=ways*x
                if not bishop:pawn+=ways*y
        return tot,pawn
    for m in heights:
        c=0;A=P=1
        for p in (0,1):
            c+=opt(m,p,0,0)
            x,y=count(m,p,0,0,0,0,0,0)
            A*=x;P*=y
            if m>=3 and n%2==0:
                yp,ye=even(*divmod(m,3),n//2)
                assert (y,x-y)==(yp,ye),(m,n,p,x,y,yp,ye)
        ans=(c,A,A-P)
        assert ans==formula(m,n),(m,n,ans,formula(m,n))
        if 2<=m<=8 and 2<=n<=8:assert A==table[m-2][n-2]
    print('rows',n,'heights',min(heights),max(heights),'states',opt.cache_info().currsize,count.cache_info().currsize,flush=True)
    for f in (count,options,best,opt): f.cache_clear()

if __name__=='__main__':
    raw()
    for n in range(1,17):
        rows(n,range(2 if n==1 else 1,1+(60 if n<=8 else 18)))

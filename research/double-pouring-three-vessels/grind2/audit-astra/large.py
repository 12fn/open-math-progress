"""Direct target search for particular large triples. No family exclusion tests."""
from collections import Counter
from functools import lru_cache
from math import gcd
from random import Random
from phases import inputs,cases4,cases8,hand4
stats=Counter()
rng=Random(8157319)

def realizable(j,k,m,w):
    # m describes the binary choices between the other two vessels.
    # Peel off each doubling of x, guessing the number f of pair moves
    # STILL TO COME when that doubling took place. These f cannot increase.
    @lru_cache(None)
    def go(d,fmax,v):
        if not d:return v==0
        mass=2**d-1
        if m*mass<=v<=(m+1)*mass:return True # put all pair steps first
        if not fmax:return False
        # A nonzero bit at s requires some rank with f<=s by index s.
        if v:
            t=v&-v
            if t<=mass and abs(v-m*mass)>2**fmax*(t-1)+t*(mass+1-t):
                return False
        for f in range(fmax+1):
            base=(m>>f)<<f
            end=base+2**f
            if v<base*mass or v>end*mass:continue
            for digit in (base,end):
                if (v-digit)%2==0 and go(d-1,f,(v-digit)//2):return True
        return False
    ok=go(j,k,w)
    go.cache_clear()
    return ok

# At a reversal the current triple is (x,y,n-x-y), with y<x.
# Carry affine functions of y through directed moves, splitting the
# integer interval at ties. Test any tie by solving for y.
def after(state,lo,hi,d,accept):
    for i,r in ((0,1),(0,2),(1,2)):
        p,b=state[i]
        q,c=state[r]
        if p==q:
            assert b!=c # constant-x coincidence impossible on our inputs
        elif (c-b)%(p-q)==0:
            val=(c-b)//(p-q)
            if lo<=val<=hi and accept(val):return True
        if not d:continue
        for u,v in ((i,r),(r,i)):
            a,h=state[u]
            slope=state[v][0]-a
            base=state[v][1]-h
            bot,top=lo,hi
            if slope>0:bot=max(bot,(-base)//slope+1)
            elif slope<0:top=min(top,(base-1)//(-slope))
            elif base<=0:continue
            if bot>top:continue
            nxt=list(state)
            nxt[u]=(2*a,2*h)
            nxt[v]=(slope,base)
            if after(nxt,bot,top,d-1,accept):return True
    return False

def safe(M,n,a,b):
    assert 0<b<n-a and a>0 and a%(n//(n&-n))
    # m bounds use the actual b and total, not a rational approximation.
    for j in range(M+1):
        J=2**j
        x=a*J
        pair=n-x
        if pair<2:break
        for k in range(M+1-j):
            T=2**k
            rem=M-j-k
            for original in (b,n-a-b):
                # y = T*original - m*pair - a*w, 0<=w<=T*(J-1).
                last=T*original
                first=last-a*T*(J-1)
                for m in range(max(0,first//pair),min(T-1,(last-1)//pair)+1):
                    low=max(1,first-m*pair)
                    high=min(pair-1,last-m*pair)
                    if low>high:continue
                    def accept(y):
                        w,r=divmod(last-m*pair-y,a)
                        return not r and realizable(j,k,m,w)
                    if pair%2==0 and low<=pair//2<=high and accept(pair//2):return False
                    if low<=x<=high and accept(x):return False
                    if rem>0 and low<x:
                        if after([(-1,x),(2,0),(-1,pair)],low,min(x-1,high),rem-1,accept):
                            return False
    return True

def brute(a,b,c,d):
    if len({a,b,c})<3:return False
    if not d:return True
    return all(brute(2*min(x,y),abs(x-y),z,d-1) for x,y,z in ((a,b,c),(a,c,b),(b,c,a)))

def compare():
    for m in range(1,9):
        for _ in range(200):
            n=rng.randrange(5*2**m+1,6*2**m)
            a=rng.randrange(1,min(n-1,10))
            if a%(n//(n&-n))==0:continue
            b=rng.randrange(1,n-a)
            got=safe(m,n,a,b)
            assert got==brute(a,b,n-a-b,m),(m,n,a,b)
            stats['brute agrees safe' if got else 'brute agrees unsafe']+=1
    assert safe(4,88,1,35) and brute(1,35,52,4)
    print('direct confirmation M=4 n=88 (1,35,52)',dict(stats),flush=True)

def direct(M,U):
    for shift in [1,64,3*U//5-15]+[rng.randrange(1,3*U//5-30) for _ in range(9)]:
        n=5*U+shift
        n+=(-n)%24
        if 5*n<28*U:
            top=2*n//5
            b=top-(top-1-((n//3-U//2)%3==1))%3
            assert safe(M,n,3,b),(M,n,3,b)
            stats['multiples 24']+=1
        n=21*U//4+1+shift%(7*U//20-20)
        while n%3!=2*U%3 or n%5 in [0,U%5]:n+=1
        assert 21*U<4*n and 5*n<28*U
        b=n//3
        while (3*b-n)%5:b-=1
        assert safe(M,n,5,b),(M,n,5,b)
        stats['Prop 3']+=1

def sizes(a,M,U):
    scale=4*a
    tab=inputs(a) if a!=2 else {}
    u=M%4
    if a==2:
        exceptions={5*U+8,11*U//2+8} if u%2 else ({21*U//4+8} if u==0 else set())
    else:
        cases=cases4+hand4 if a==4 else cases8
        exceptions={v*U//(a*a)+b for v,b,mu in cases if mu==u}
    candidates=set(exceptions)
    for q in range(1,5*a):
        if gcd(q,5*a)!=1:continue
        for center in (5*U//scale+1,28*U//(5*scale)-5*a,
                       rng.randrange(5*U//scale+1,28*U//(5*scale)-5*a)):
            candidates.add((center+(q-center)%(5*a))*scale)
    for n in sorted(candidates):
        q=n//scale
        if q%5==0:continue
        assert n==q*scale and q%2 and 5*U<n and 5*n<28*U
        choices=[[0,3,-9,-1,-3][q%5]] if a==2 else tab[q%(5*a),u]
        ok=False
        for h in choices:
            assert (12*q+h)%5==0
            b=(12*q+h)//5
            ok|=safe(M,n,a,b)
            stats[f'a={a} individual triples']+=1
        if not ok:
            assert n in exceptions,(M,n,a,choices)
            stats[f'a={a} all choices fail in exception list']+=1
        else:stats[f'a={a} sums with success']+=1

if __name__=='__main__':
    compare()
    for m in [12,13,14,15,30,31,32,33,*range(35,51),63,64,65,66,95,96,97,98,127,128]:
        U=2**m
        direct(m,U)
        for a in (2,4,8):
            if m>={2:12,4:30,8:35}[a]:sizes(a,m,U)
        print('M',m,'cumulative',sum(stats.values()),flush=True)
    print(dict(stats))

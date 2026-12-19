"""Exact labelled-triple tie search, without using any family exclusions."""
from functools import lru_cache
from random import Random
from math import gcd
pairs=((0,1),(1,2),(0,2))

def brute(state,M):
    if M==0:
        return min(state)>0
    if not min(state):
        return False
    for i,j in pairs:
        x,y=state[i],state[j]
        if not brute((2*min(x,y),abs(x-y),state[3-i-j]),M-1):
            return False
    return True

def possible(m,k,j,w):
    # Read one move forward. A pair move consumes a bit of m. A
    # doubling contributes one digit now and doubles later weights.
    @lru_cache(None)
    def dp(f,t,v):
        step=1<<f
        p=(m>>f)*step
        n=(1<<t)-1
        if not p*n<=v<=(p+step)*n:
            return False
        if not f or not t:
            return True
        if dp(f-1,t,v):return True
        if (v-p)&1:return False
        return dp(f,t-1,(v-p)//2) or dp(f,t-1,(v-p-step)//2)
    result=dp(k,j,w)
    dp.cache_clear()
    return result

def suffix(n,x,low,high,remaining,hit):
    # Variable Y denotes the content doubled by the reversal.
    # Propagate affine integer entries on the allowed range of Y.
    def test(values,L,R,left):
        for i,j in pairs:
            a,p=values[i]
            b,q=values[j]
            # positive diff means i is smaller
            d=b-a; r=q-p
            if d==0:
                if r==0:
                    # Vertical tie. Rare in the small cross-checks.
                    if any(hit(t) for t in range(L,R+1)):return True
                    continue
                if r<0:a,b,p,q=b,a,q,p
                if left and test(((2*a,2*p),(b-a,q-p),values[3-i-j]),L,R,left-1):
                    return True
                continue
            if d<0:
                a,b,p,q,d,r=b,a,q,p,-d,-r
            t,rem=divmod(-r,d)
            if not rem and L<=t<=R and hit(t):return True
            if left:
                end=min(R,t-int(rem==0))
                start=max(L,t+1)
                if end>=L and test(((2*b,2*q),(-d,-r),values[3-i-j]),L,end,left-1):return True
                if start<=R and test(((2*a,2*p),(d,r),values[3-i-j]),start,R,left-1):return True
        return False
    return test(((-1,x),(2,0),(-1,n-x)),low,high,remaining-1)

def safe(n,a,b,M):
    assert min(a,b,n-a-b)>0
    for j in range(M+1):
        x=a<<j
        s=n-x
        if s<2:break
        for k in range(M-j+1):
            budget=M-j-k
            T=1<<k
            span=T*(x-a)
            for side,B in enumerate((b,n-a-b)):
                value=T*B
                # y=z
                if not side and s%2==0:
                    t=value-s//2
                    for m in range(max(0,-((span-t)//s)),min(T-1,t//s)+1):
                        if (t-s*m)%a==0 and possible(m,k,j,(t-s*m)//a):
                            return False
                # y=x or y<x, always with n-x-y positive
                for m in range(max(0,-((span+x-value)//s)),min(T-1,(value-1)//s)+1):
                    z=value-m*s
                    def hit(y):
                        return (z-y)%a==0 and possible(m,k,j,(z-y)//a)
                    low=max(1,z-span)
                    high=min(s-1,z)
                    if low<=x<=high and hit(x):return False
                    high=min(high,x-1)
                    if budget and low<=high and suffix(n,x,low,high,budget,hit):
                        return False
    return True

def selftest():
    rng=Random(112358)
    unsafe=0
    for _ in range(2000):
        M=rng.randrange(0,9)
        n=rng.randrange(3,7*(1<<M)+1)
        a,t=sorted(rng.sample(range(1,n),2))
        direct=brute((a,t-a,n-t),M+1)
        assert safe(n,a,t-a,M)==direct,(n,a,t-a,M)
        unsafe+=not direct
    print('matched direct zero search on 2000 triples, unsafe',unsafe)

def witness(n,a,p,d):
    return a*(p*n//d)-(a*p//d)*n

gap=688650664411
def exception():
    from data import records
    B=1<<37
    n=gap<<11
    assert all(gap%i for i in range(2,1+__import__('math').isqrt(gap)))
    assert 5*B<gap and 5*gap<28*B and gap%2 and gap<2**40
    assert (n-(1<<46))%8==0 and n-(1<<46)<6*2**48
    print('gap prime',gap,'n',n,'s mod 15',gap*pow(B,-1,15)%15,'D',28*B-5*gap)
    seen=set()
    passed=[]
    for e,f,i,(L,R,a,p,d),bad in records():
        if e or not L*B<=10000*gap<=R*B:continue
        assert any((gap-b*B)%h==0 for h,b in bad)
        b=witness(n,a,p,d)
        if (a,b) in seen:continue
        seen.add((a,b))
        if safe(n,a,b,48):
            passed.append((f,L,R,a,p,d,b))
            if len(passed)<=3:print('safe despite exclusion',passed[-1])
    assert len(seen)==1547 and not passed
    print('N=49 distinct applicable triples',len(seen),'actually safe',len(passed))

if __name__=='__main__':
    selftest()
    exception()

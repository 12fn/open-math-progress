"""Stand-alone integer verifier. Run with python -B check_small.py (assertions on)."""
from pathlib import Path
import json
from math import isqrt, prod
from functools import cache
if not __debug__: raise SystemExit("run without -O and without PYTHONOPTIMIZE")

def spectrum(N,r):
    if N==8:return [8]*r+[0]*(7-r)
    return [[0]*11,[12]+[0]*10,[12,12]+[0]*9,[-4]+[0]*5+[8]*5,
            [0]*5+[8]*6,[0]*4+[8]*6+[12],[0]+[4]*6+[12]*4,
            [4]*6+[12]*5,[4]*5+[12]*5+[16],[4]*4+[12]*5+[16]*2,
            [0]+[12]*10][r]

def positive(vals):
    # Newton coefficients at 0,1,...,degree
    while vals:
        assert vals[0]>=0
        vals=[vals[k+1]-vals[k] for k in range(len(vals)-1)]

def moment_check(N,r,t,a,cut):
    n=N-1
    mu=N*N*r-4*a
    scale=1000*N*n
    y=0 if cut is None else isqrt(max(0,(n*(N*(cut+1)+16*a*a)-mu*mu)*1000000//(n-1)))
    gap=[]
    for j in range(t,t+N):
        x=N*j*scale+1000*mu
        assert x>=y
        target=prod((N*j+e)*scale for e in spectrum(N,r))
        gap.append(target-(x-y)**(n-1)*(x+(n-1)*y))
    positive(gap)

# Least square sum of k entries in one congruence class and l
# in the class two units away, together summing to total.
@cache
def minimum(k,l,z,total):
    if k+l==0:return 0 if total==0 else 10**12
    X=[z%4]*k+[(z+2)%4]*l
    delta=total-sum(X)
    assert delta%4==0
    for _ in range(abs(delta)//4):
        if delta>0:X[X.index(min(X))]+=4
        else:X[X.index(max(X))]-=4
    return sum(x*x for x in X)

def vectors(N,r,a,u,cut):
    allowed=range(-2*a,2*a+1,4)
    def cost(i,x):
        b=u if i<u else N-u
        return N*(r*r+minimum(b-1,N-b,r,x-r))-2*x*x
    @cache
    def cheap(i,s):
        if i==N:return 0 if s==0 else 10**12
        return min(cost(i,x)+cheap(i+1,s-x) for x in allowed)
    def gen(g,rem,lim):
        i=len(g)
        if cheap(i,rem)>lim:return
        if i==N:
            assert rem==0
            yield g
            return
        for x in allowed:
            if i not in (0,u) and x<g[-1]:continue
            yield from gen(g+[x],rem-x,lim-cost(i,x))
    yield from gen([],4*a,cut)
    cheap.cache_clear()

def completions(N,r,u,g,cut):
    # At each step the active vertices have residual sums b and
    # remaining numbers k,l of incident entries of the two types.
    typ=[0]*u+[1]*(N-u)
    b=[x-r for x in g]
    k=[typ.count(x)-1 for x in typ]
    l=[N-1-x for x in k]
    S=[[0]*N for i in range(N)]
    for i in range(N):S[i][i]=r
    def least(i):return minimum(k[i],l[i],r,b[i])
    def walk(i,j,limit):
        if i==N-1:
            assert not any(b)
            yield [row.copy() for row in S]
            return
        if j==N:
            yield from walk(i+1,i+2,limit)
            return
        cross=typ[i]!=typ[j]
        counts=l if cross else k
        c=(r+2*cross)%4
        low=-isqrt(limit//2)
        if j>i+1 and (typ[j],g[j])==(typ[j-1],g[j-1]) and all(row[j]==row[j-1] for row in S[:i]):
            low=max(low,S[i][j-1])
        prev=least(i)+least(j)
        counts[i]-=1;counts[j]-=1
        other=sum(least(h) for h in range(i+1,N) if h!=j)
        for x in range(low+(c-low)%4,isqrt(limit//2)+1,4):
            b[i]-=x;b[j]-=x
            req=least(i)+least(j)
            assert req+2*x*x>=prev
            if req+other+2*x*x<=limit:
                S[i][j]=S[j][i]=x
                yield from walk(i,j+1,limit-2*x*x)
            b[i]+=x;b[j]+=x
        counts[i]+=1;counts[j]+=1
    budget=(cut+2*sum(x*x for x in g))//N-N*r*r
    yield from walk(0,1,budget)

def actual(S,t):
    # det(U^T K U) via fraction-free elimination
    N=len(S)
    B=[[N*t*(1+int(i==j))+S[i][j]-S[i][0]-S[0][j]+S[0][0]
        for j in range(1,N)] for i in range(1,N)]
    p=1
    for i in range(N-2):
        assert B[i][i]>0
        for j in range(i+1,N-1):
            for k in range(i+1,N-1):
                B[j][k],rem=divmod(B[i][i]*B[j][k]-B[i][k]*B[j][i],p)
                assert rem==0
        p=B[i][i]
    return B[-1][-1]

def exception(S,t,g,a):
    # K is a Gram matrix of m sign rows. If |g_i|=2a throughout,
    # delete a forced rows. Then for any subset of odd size the
    # column sum has squared norm at least the number of rows left.
    N=len(g)
    m=(N-1)*t+S[0][0]
    def entry(i,j):return S[i][j]+t*(N*(i==j)-1)
    if (N,t,a)==(8,1,4):
        B=[i for i,x in enumerate(g) if x==-4]
        return (sum(entry(i,j) for i in B for j in B)==0 and
                any(sum(entry(i,j) for i in B)!=0 for j in range(N)))
    B=[i for i,x in enumerate(g) if x<0]
    if not a or not all(abs(x)==2*a for x in g) or len(B)%2!=1:return False
    return sum(entry(i,j)-a for i in B for j in B)<m-a

def check(N,r,t,caps):
    assert 0<len(caps)<100 and all(0<=c<=100000 for c in caps)
    count=bad=0
    moment_check(N,r,t,len(caps),None)
    for a,cut in enumerate(caps):
        moment_check(N,r,t,a,cut)
        for u in range(a%2,N//2+1,2):
            for g in vectors(N,r,a,u,cut):
                for S in completions(N,r,u,g,cut):
                    count+=1
                    assert [sum(row) for row in S]==g
                    assert N*sum(x*x for row in S for x in row)-2*sum(x*x for x in g)<=cut
                    start=t
                    if actual(S,t)>N*prod(N*t+x for x in spectrum(N,r)):
                        assert exception(S,t,g,a)
                        start=t+1
                        bad+=1
                    positive([N*prod(N*j+x for x in spectrum(N,r))-actual(S,j) for j in range(start,start+N)])
    return count,bad

if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('small.json').read_text())
    assert [(N,r,t) for N,r,t,*_ in rows]==([(8,r,t) for r,t in enumerate([1,1,2,3,2,1],1)] + [(12,r,4) for r in range(1,11)])
    for N,r,t,caps,count,bad in rows:
        assert check(N,r,t,caps)==(count,bad)
        print(N-1,r,t,count,bad)

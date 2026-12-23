# Independent test of Theorem 1: exact DP over reachable optimal chains, plus full enumeration of ordered sequences, plus exact ties.
import random,sys
from fractions import Fraction as F
from functools import lru_cache
rng=random.Random(20261223)
def dp(M,K,f,b):  # b[1..K]; A[k][n]=set of maximisers
    V=[None]*(K+2); A=[None]*(K+2); V[K+1]=[F(1)]*(M+1)
    pw=[f**i for i in range(M+1)]
    for k in range(K,0,-1):
        V[k]=[F(1)];A[k]=[set()]
        for n in range(1,M+1):
            x=[(1-pw[n-r])*V[k+1][r] for r in range(n)]; m=max(x)
            A[k].append({r for r in range(n) if x[r]==m}); V[k].append(1+b[k]*m)
    lo=[];hi=[];S={M}; tie=False
    for k in range(1,K+1):
        T=set()
        for n in S:
            if n==0: T.add(0)
            else: T|=A[k][n]; tie|=len(A[k][n])>1
        S=T; lo.append(min(S));hi.append(max(S))
    assert max(S)==0
    return lo,hi,tie,V[1][M],A
def comps(n,k):
    if n==0: yield ();return
    if k==0: return
    for a in range(1,n+1):
        for r in comps(n-a,k-1): yield (a,)+r
def S(v,f,b):
    x=F(1)
    for j in range(len(v),0,-1): x=1+b[j]*(1-f**v[j-1])*x
    return x
def rb(K,mode):
    if mode==0: c=F(rng.randint(1,400),rng.randint(1,400)); return [None]+[c]*K
    if mode==1: return [None]+[F(rng.randint(1,30),rng.randint(1,30)) for _ in range(K)]
    if mode==2: return [None]+[F(10)**rng.randint(-5,5) for _ in range(K)]
    return [None]+[F(rng.choice([1,1000]),rng.choice([1,1000])) for _ in range(K)]
def rf(): 
    return rng.choice([F(rng.randint(1,96),97),F(rng.randint(1,9),1000),1-F(rng.randint(1,30),1000),F(1,2),F(rng.randint(1,18),19)])
n1=n2=n3=tt=0
# (A) enumeration agrees with DP; optimal are nonincreasing
for _ in range(150):
    M=rng.randint(1,9);K=rng.randint(1,M);b=rb(K,rng.randint(0,3));f=rf()
    c=list(comps(M,K));x=[S(v,f,b) for v in c];m=max(x);o=[v for v,y in zip(c,x) if y==m]
    lo,hi,_,val,A=dp(M,K,f,b); assert val==m
    assert all(list(v)==sorted(v,reverse=True) for v in o)
    left=[[M-sum(v[:j]) for v in o] for j in range(1,K+1)]
    assert lo==[min(l) for l in left] and hi==[max(l) for l in left]; n1+=1
# (B) order in f and in beta
def cmpf(M,K,b,f1,f2):
    global tt
    a=dp(M,K,f1,b);c=dp(M,K,f2,b);tt+=a[2]+c[2]
    assert all(x<=y for x,y in zip(c[1],a[0])),("f",M,K,b,f1,f2,a[:2],c[:2])
def cmpb(M,K,b,b2,f):
    global tt
    a=dp(M,K,f,b);c=dp(M,K,f,b2);tt+=a[2]+c[2]
    assert all(x<=y for x,y in zip(a[1],c[0])),("b",M,K,b,b2,f)   # smaller beta majorizes: less left
for _ in range(1500):
    M=rng.randint(4,26);K=rng.choice([M,M,rng.randint(1,M),3,2]);K=min(K,M);b=rb(K,rng.randint(0,3))
    f1,f2=sorted([rf(),rf()])
    if rng.random()<.5: f2=f1+(1-f1)/rng.choice([20,100,1000])
    if f1<f2: cmpf(M,K,b,f1,f2);n2+=1
    b2=[None]+[x*(1+F(rng.randint(1,40),rng.choice([5,50,1000]))) for x in b[1:]]
    b2[1]=F(rng.randint(1,9),rng.randint(1,9))
    cmpb(M,K,b,b2,f1);n3+=1
print("A",n1,"f",n2,"beta",n3,"ties so far",tt)
# (C) exact ties: S is affine in each beta_j, so bisect beta_j to a switch and solve for the tie
def one(A,M,K,pick):
    v=[];n=M;k=1
    while n: r=pick(A[k][n]);v.append(n-r);n=r;k+=1
    return tuple(v)
nt=big=0
for _ in range(700):
    M=rng.randint(4,18);K=min(M,rng.choice([M,M,3,4,5]));f=rf();b=rb(K,rng.randint(0,2))
    if K<2: continue
    j=rng.randint(2,K); same=rng.random()<.3
    def setb(x):
        c=list(b); c[j]=x; return c
    x0,x1=F(1,10**4),F(10**4); v0=one(dp(M,K,f,setb(x0))[4],M,K,min);v1=one(dp(M,K,f,setb(x1))[4],M,K,min)
    if v0==v1: continue
    tie=None
    for it in range(60):
        # crossing of the affine functions for v0,v1
        a0=S(v0,f,setb(F(0)));s0=S(v0,f,setb(F(1)))-a0;a1=S(v1,f,setb(F(0)));s1=S(v1,f,setb(F(1)))-a1
        if s0==s1: break
        x=(a0-a1)/(s1-s0); d=dp(M,K,f,setb(x))
        if d[3]==S(v0,f,setb(x)): tie=(x,d);break
        v1=one(d[4],M,K,min)
        if S(v1,f,setb(x))==S(v0,f,setb(x)): break
    if not tie: continue
    x,d=tie;bb=setb(x); assert d[2]; nt+=1; big+= any(h-l>1 for l,h in zip(d[0],d[1]))
    for eps in (F(1,10**7),F(1,100),F(1,3)):
        g=f+(1-f)*eps; cmpf(M,K,bb,f,g); cmpf(M,K,bb,f*(1-eps),f)
        cmpb(M,K,bb,[None]+[y*(1+eps) for y in bb[1:]],f); cmpb(M,K,[None]+[y/(1+eps) for y in bb[1:]],bb,f)
print("C exact ties at optimum",nt,"with leftover gap >1:",big)
# (D) controls: is a weaker monotonicity false? larger K at the same f, first part monotone in M
# (E) weak increase of only one beta_j: does (iii) survive with <=?
bad=0
for _ in range(1500):
    M=rng.randint(4,12);K=M;b=rb(K,rng.randint(0,2));f=rf();j=rng.randint(2,K);c=list(b);c[j]*=1+F(rng.randint(1,30),10)
    a=dp(M,K,f,b);e=dp(M,K,f,c); bad+= not all(x<=y for x,y in zip(a[1],e[0]))
print("E only one beta_j raised: violations",bad)

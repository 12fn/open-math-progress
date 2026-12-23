"""Referee program 3: finite parts of the M>=13 proof, recomputed another way, plus stress tests of each lemma.
(a) Phi at f=1/M over ALL partitions, 9<=M<=24: Lemma A, Lemma B, and optimum has a part>=3 and >=m1+1 parts.
(b) 13<=M<=59: Lemma B comparison, integer arithmetic.   (c) 13<=M<=399: exact DP over all sequences at d=1, all optimal partitions listed.
(d) Theorem 7.1 and its N=M version on random/critical rational f, exact."""
import random,sys
from fractions import Fraction as F
from math import comb,isqrt
from functools import lru_cache
def parts(n,m):
    if n==0: yield(); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def m1(M): # least m with 2*(M-1)^(M-2)*(2M-m-3) <= M^(M-2)*(M-1)
    return next(m for m in range(M+1) if 2*(M-1)**(M-2)*(2*M-m-3)<=M**(M-2)*(M-1))
def PhiI(v,M):   # M^(M+1)*Phi(v) at f=1/M: tail sums of integers; value a-k/M -> aM-k
    ks={k:v.count(k) for k in v}
    vals=sorted({0}|{a*M-k for k in ks for a in range(k+1) if a*M>k}); tot=0; prev=0
    for t in vals:
        c=1
        for k,n in ks.items(): c*=sum(comb(k,a)*(M-1)**(k-a) for a in range(k+1) if a*M-k<=t)**n
        tot+=t*(c-prev); prev=c
    assert prev==M**M; return tot
for M in range(9,25):
    P=[(PhiI(v,M),v) for v in parts(M,M)]; b=max(P)[0]; O=[v for x,v in P if x==b]
    if M>=13: assert all(v[0]>=3 and v.count(1)>=m1(M) and len(v)>=m1(M)+1 for v in O)
    print("Phi",M,O,"m1",m1(M))
for M in range(13,60):
    ks=[k for k in range(M//2+1) if M-2*k>=m1(M)]
    riv=max(PhiI((3,)+(2,)*k+(1,)*(M-3-2*k),M) for k in range((M-3)//2+1)); assert max(PhiI((2,)*k+(1,)*(M-2*k),M) for k in ks)<riv
for M in range(60,3000): assert m1(M)>0.64*M-0.3
print("(b) ok; (5.2) checked for 60<=M<3000")
def best(n_max,p,q): # f=p/q; T[n]=q^n B_n; arg sets of first parts
    T=[1];A=[[]]
    for n in range(1,n_max+1):
        c=[(q**n+(q**k-p**k)*T[n-k],k) for k in range(1,n+1)]; x=max(c)[0]; T.append(x); A.append([k for y,k in c if y==x])
    return T,A
def allopt(A,n):
    if n==0: return [()]
    return [(k,)+r for k in A[n] for r in allopt(A,n-k)]
memo={}; big=0
for M in range(13,400):
    c=max(4,isqrt(169*M//100)); 
    while 100*c*c<169*M: c+=1
    if c not in memo: memo[c]=best(min(399,int(c*c/1.69)+1),1,c)[1]
    O=allopt(memo[c],M); assert O
    for v in O: assert v[0]<=2 and len(v)<m1(M)+1 and v!=(1,)*M and list(v)==sorted(v,reverse=True)
    big=max(big,len(v)/(m1(M)+1))
print("(c) ok 13<=M<=399, worst parts/(m1+1)",big)
def S(v,f):
    t=F(1);p=F(1)
    for k in v: p*=1-f**k; t+=p
    return t
def maj(a,b): return all(sum(a[:i])>=sum(b[:i]) for i in range(1,sum(a)+1))
random.seed(5)
for M in range(2,23):
    fs=sorted({F(random.randint(1,q-1),q) for q in [random.randint(2,2000) for _ in range(400)]}|{F(1,k) for k in range(2,60)}|{F(i,120) for i in range(1,120)})
    last=lastE=None; shapes=[]
    for f in fs:
        _,A=best(M,f.numerator,f.denominator); O=allopt(A,M)
        if last: assert all(maj(a,b) for a in O for b in last),(M,f)
        if O!=last: shapes.append(O)
        last=O
        # N=M: the uniform placement is worth S - (1-f)^M
        if M<=14:
            Q=[(S(v,f)-((1-f)**M if len(v)==M else 0),v) for v in parts(M,M)]; x=max(Q)[0]; E=[v for y,v in Q if y==x]
            U=(1,)*M; want=[(2,)+(1,)*(M-2)] if U in O else O
            assert sorted(E)==sorted(want),(M,f,E,O)
            if lastE: assert all(maj(a,b) for a in E for b in lastE)
            lastE=E
    print("(d)",M,len(shapes),"shapes; ordered",flush=True)
print("ALL OK")

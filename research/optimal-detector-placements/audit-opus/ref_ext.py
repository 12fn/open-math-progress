"""Referee program 4 (tests for ../equal-sites.md and for Conjecture D of ../CONJECTURES.md, now Corollary 2 in ../discounts-and-large-numbers.md).
(1) N=M: the closed formula for V(2,1^(M-2))-V(1^M), against the definition.
(2) discounted recursion B_n = 1 + beta max (1-f^(n-r)) B_r: order in f, exact fractions.   (3) first part can fall when n grows (Weber 1985)."""
import random
from fractions import Fraction as F
from ref_values import V
for M in range(3,13):
    for i in range(1,24):
        for j in range(i+1,25):
            f,d=F(i,24),F(j,24); Q=(1-f)**(M-2); D=V((2,)+(1,)*(M-2),f,d,M)-V((1,)*M,f,d,M)
            assert D==d*(d-f)+Q*(1-f)*(2*max(f,d*(1-d)/(1-f))-d-f) and D>0
print("(1) formula for V(2,1..1)-V(1..1) at N=M exact, and positive")
def best(n_max,f,be):
    T=[F(1)];A=[[]]
    for n in range(1,n_max+1):
        c=[(1+be*(1-f**k)*T[n-k],k) for k in range(1,n+1)]; x=max(c)[0]; T.append(x); A.append([k for y,k in c if y==x])
    return A
def allopt(A,n): return [()] if n==0 else [(k,)+r for k in A[n] for r in allopt(A,n-k)]
def maj(a,b): return all(sum(a[:i])>=sum(b[:i]) for i in range(1,sum(a)+1))
random.seed(1); npairs=0
fs=sorted({F(i,60) for i in range(1,60)}|{F(random.randint(1,199),200) for _ in range(60)}|{F(1,k) for k in range(2,30)})
for be in (F(1,10),F(1,2),F(9,10),F(1),F(3,2),F(5)):
    prev=None
    for f in fs:
        A=best(16,f,be); O=[allopt(A,n) for n in range(17)]
        for n in range(17): assert all(list(v)==sorted(v,reverse=True) for v in O[n])
        if prev:
            for n in range(1,17): assert all(maj(a,b) for a in O[n] for b in prev[n]); npairs+=1
        prev=O
print("(2) ordered in f for 6 values of beta, pairs",npairs)
ex=[(str(f),n,A[n],A[n+1]) for f in fs for A in [best(24,f,F(1))] for n in range(1,24) if max(A[n+1])<min(A[n])]
print("(3) first part falls as n grows:",len(ex),ex[:3])

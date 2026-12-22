# Written by the referee: everything is measured by direct window sums of a permutation
from math import gcd
from fractions import Fraction as Fr
import numpy as np, sys
def inv(a,m): # least positive x with a x = +-1 mod m
    for x in range(1,m+1):
        if (a*x)%m in (1%m,(m-1)%m): return x
def par(n,k): return inv(n,k), inv(k,n)   # b,t
def disc2(p,k): # doubled discrepancy by definition
    n=len(p); a=np.array(p,dtype=np.int64); assert sorted(p)==list(range(1,n+1))
    c=np.concatenate([[0],np.cumsum(np.concatenate([a,a[:k]]))]); w=c[k:k+n]-c[:n]
    return int(np.max(np.abs(2*w-k*(n+1))))
def B2(n,k): # doubled rounded bound of Theorem 11
    b=inv(n,k); x=Fr(k,b) # = 2 * k/(2b)
    par_=0 if n%2 else 1 # doubled lattice: even numbers if n odd, odd numbers if n even
    v=-(-x.numerator//x.denominator)
    while v%2!=par_: v+=1
    return v
def pairs(N,lo=5):
    for n in range(lo,N+1):
        for k in range(2,(n+1)//2):
            if 2*k<n and gcd(n,k)==1: yield n,k
def word_to_perm(d2,n,t): # doubled word d; x_j=t-sum; pi_i = mu + x_{it}
    dd=list(d2)*2; x=[sum(dd[j:j+t]) for j in range(n)]
    assert sorted(x)==list(range(-(n-1),n,2)), 'sums'
    p=[(n+1+x[i*t%n]) for i in range(n)]; assert all(v%2==0 for v in p); return [v//2 for v in p]
def lift(d2,n,t): # lemma, doubled entries
    M=n-1
    def ins(d,target,s):
        m=len(d); dd=d+d
        j=[j for j in range(m) if sum(dd[j:j+t])==target]; assert len(j)==1; j=j[0]
        d=d[j:]+d[:j]; P=d[:t]
        return P+[v+4*s for v in P]+[P[0]+2*s]+P[1:]+d[t:]
    d=ins(list(d2),M,1); d=ins(d,-M,-1); return d,n+4*t

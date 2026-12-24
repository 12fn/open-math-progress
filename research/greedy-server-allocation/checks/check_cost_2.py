"""Theorem C, program 2: solves the two-centre Markov chain itself (global balance, exact elimination), N=3..9."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def solve(c,d,N):        # state n = jobs at centre 1; rates min(n,c) down, min(N-n,d) up
    Q=[[F(0)]*(N+1) for _ in range(N+1)]
    for n in range(N+1):
        for m,r in ((n-1,min(n,c)),(n+1,min(N-n,d))):
            if r: Q[m][n]+=r; Q[n][n]-=r
    A=[Q[i]+[F(0)] for i in range(N)]+[[F(1)]*(N+2)]
    for i in range(N+1):
        k=next(k for k in range(i,N+1) if A[k][i]); A[i],A[k]=A[k],A[i]; v=A[i][i]; A[i]=[x/v for x in A[i]]
        for k in range(N+1):
            if k!=i and A[k][i]: w=A[k][i]; A[k]=[x-w*y for x,y in zip(A[k],A[i])]
    return sum(A[n][-1]*min(n,c) for n in range(N+1))
cases=0
for N in range(3,10):
    p=F(1,N+1); prof=lambda c,d: solve(c,d,N)-(c+d)*p
    s=prof(1,1); assert prof(2,1)<s and prof(1,2)<s        # greedy stops at once
    best=max(prof(c,d) for c in range(1,N+1) for d in range(1,N+1)); assert best>=prof(N,N)==F(N*(N-3),2*(N+1))
    cases+=1; assert s==F(N-2,N+1)
    print(N,"stops with",s,"best profit",best,"ratio",float(best/s))
assert cases==7 and best==F(363,115)
print("CHECK PASSED")

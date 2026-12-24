"""Theorem C, program 1: exact, by the generating coefficients. Two centres, workloads 1 and 1, N jobs, price 1/(N+1)."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def th(c,N):
    def f(k):
        v=[F(1)]
        for n in range(1,N+1): v.append(v[-1]/min(n,k))
        return v
    x,y=f(c[0]),f(c[1]); G=lambda s:sum(x[i]*y[s-i] for i in range(s+1)); return G(N-1)/G(N)
greedy_ratio=lambda N:F(N*(N-3),2*(N-2))
cases=0
for N in list(range(3,41))+[100]:
    p=F(1,N+1); a=th((1,1),N); b=th((2,1),N); assert a==F(N,N+1) and b==(3-F(4,2**N))/(3-F(2,2**N))
    if N>3: assert greedy_ratio(N)>=1
    cases+=1; assert b-a<p and b==th((1,2),N)
    greedy=a-2*p; full=th((N,N),N)-2*N*p; assert greedy==F(N-2,N+1) and full==F(N*(N-3),2*(N+1))
    assert full/greedy==F(N*(N-3),2*(N-2))
# if only the extra servers are charged: ratio between about N/2 and N
    extra=(F(N,2)-(2*N-2)*p)/a; assert extra==(F(N,2)-F(2*N-2,N+1))*F(N+1,N) and extra<=N
assert cases==39 and round(float(full/greedy),4)==49.4898 and extra>F(48)
print("N=3..40,100 exact; ratio at 100:",float(full/greedy))
print("CHECK PASSED")

"""The example with N = 26 in section 16 of proof.md: a local optimum of the closed network that loses more than 0.0018.  Exact fractions, two
evaluators: convolution, and exact mean value analysis (a recursion on the number of jobs with the marginal probabilities, no normalising constants)."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
def con(rs,cs,N):
    g=[F(1)]+[F(0)]*N
    for r,c in zip(rs,cs):
        a=[F(1)]
        for n in range(1,N+1): a.append(a[-1]*r/min(n,c))
        g=[sum(g[i]*a[n-i] for i in range(n+1)) for n in range(N+1)]
    return g[N-1]/g[N]
def mva(rs,cs,N):      # marginals p_i(k|n); waiting time from the arrival theorem
    p=[[F(1)] for _ in rs]; X=F(0)
    for n in range(1,N+1):
        W=[r*sum(F(k,min(k,c))*p[i][k-1] for k in range(1,n+1)) for i,(r,c) in enumerate(zip(rs,cs))]; X=n/sum(W)
        for i,(r,c) in enumerate(zip(rs,cs)):
            q=[None]+[r*X/min(k,c)*p[i][k-1] for k in range(1,n+1)]; q[0]=1-sum(q[1:]); p[i]=q
    return X
N=26; A,B=(1,4,4,15),(2,3,3,16); rs=[F(3911,12500),F(999653,10**6),F(999653,10**6),F(2905753,500000)]
a,b=con(rs,A,N),con(rs,B,N); assert mva(rs,A,N)==a and mva(rs,B,N)==b,"the two evaluators"
assert sum(A)==sum(B)==24 and 1-a/b>F(18,10**4),"the loss"; m=[]
for i in range(4):
    for j in range(4):
        if i!=j and A[j]>1:
            z=list(A); z[i]+=1; z[j]-=1; t=con(rs,z,N); assert mva(rs,z,N)==t,"the two evaluators"; assert t<a,"a single move is not worse"; m.append(t/a-1)
assert len(m)==9 and "%.8f %.4e"%(1-a/b,max(m))=="0.00180243 -1.0913e-07",(len(m),float(1-a/b),float(max(m)))
print("N",N,"workloads",*rs,"local optimum",A,"loss against",B,"%.8f"%(1-a/b),"best single move %.4e"%max(m)); print("CHECK PASSED")

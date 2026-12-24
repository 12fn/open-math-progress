"""Theorem B, program 2, no shared code: throughput by exact mean-value recursion on the marginal laws
(arrival theorem, T(n) rho_i p_i(j-1|n-1) = min(j,c_i) p_i(j|n)), fractions; greedy against all allocations."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def T(rho,c,N):
    M=len(rho); p=[[F(1)] for _ in rho]
    for n in range(1,N+1):
        q=[]; tot=F(0)
        for i in range(M):
            u=[rho[i]*p[i][j-1]/min(j,c[i]) for j in range(1,n+1)]; q.append(u); tot+=sum(j*x for j,x in enumerate(u,1))
        t=n/tot; p=[]
        for u in q: v=[t*x for x in u]; p.append([1-sum(v)]+v)
    return t
def allocs(M,C):
    if M==1: yield (C,); return
    for a in range(1,C-M+2):
        for r in allocs(M-1,C-a): yield (a,)+r
ends=[]
for rho,N,Cm in (((1,2,3),40,8),((1,1,2),40,8),((2,3,4),40,8),((1,2,2),30,8)):
    rho=tuple(F(r) for r in rho); memo={}
    def th(c):
        if c not in memo: memo[c]=T(rho,c,N)
        return memo[c]
    g=(1,1,1)
    for C in range(4,Cm+1):
        cand=[g[:i]+(g[i]+1,)+g[i+1:] for i in range(3)]; g=max(cand,key=th)
        assert th(g)==max(map(th,allocs(3,C))),(rho,C,g)
    ends.append(g); print(tuple(map(int,rho)),"N",N,"greedy",g,"best for every C up to",Cm)
assert ends==[(2,3,3),(2,2,4),(2,3,3),(2,3,3)],ends
print("CHECK PASSED")

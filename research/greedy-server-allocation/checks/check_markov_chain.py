"""Program 3: solves the continuous-time Markov chain itself (cyclic route 1->2->3->1, rate min(n_i,c_i)/load_i),
global balance equations in exact fractions, no product form used. N = 3, 4, 5 rows of the table: every state of the
greedy path and the better allocation."""
import sys
from fractions import Fraction as F
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
def chain(load,c,N):
    S=[(i,j,N-i-j) for i in range(N+1) for j in range(N+1-i)]; ix={s:k for k,s in enumerate(S)}; n=len(S)
    A=[[F(0)]*(n+1) for _ in range(n)]
    for s in S:
        for i in range(3):
            if s[i]:
                r=F(min(s[i],c[i]),load[i]); t=list(s); t[i]-=1; t[(i+1)%3]+=1
                A[ix[tuple(t)]][ix[s]]+=r; A[ix[s]][ix[s]]-=r
    A[-1]=[F(1)]*(n+1)
    for k in range(n):
        p=next(q for q in range(k,n) if A[q][k]!=0); A[k],A[p]=A[p],A[k]; d=A[k][k]; A[k]=[v/d for v in A[k]]
        for q in range(n):
            if q!=k and A[q][k]!=0: m=A[q][k]; A[q]=[u-m*v for u,v in zip(A[q],A[k])]
    pi=[A[k][n] for k in range(n)]; assert all(p>0 for p in pi) and sum(pi)==1
    f=[sum(p*F(min(s[i],c[i]),load[i]) for p,s in zip(pi,S)) for i in range(3)]; assert f[0]==f[1]==f[2]
    return f[0]
PRINTED={3:(F(108291,10499365),F(138338,13412231)),4:(F(5552588,160916145),F(4105485,118939733)),
         5:(F(2673407150,70719628957),F(521505430,13793066809))}
ROWS={3:((55,56,152),(1,2,3),(2,2,2)),4:((12,34,65),(2,2,4),(2,3,3)),5:((11,30,86),(2,2,5),(2,3,4))}
rows=steps=0
for N,(r,g,b) in ROWS.items():
    c=(1,1,1)
    while sum(c)<sum(g):
        v=sorted(((chain(r,tuple(x+(k==i) for k,x in enumerate(c)),N),i) for i in range(3)),reverse=True); assert v[0][0]>v[1][0]
        steps+=1; c=tuple(x+(k==v[0][1]) for k,x in enumerate(c))
    assert c==g; tg,tb=chain(r,g,N),chain(r,b,N); assert tg<tb and (tg,tb)==PRINTED[N]; rows+=1; print(N,r,g,tg,b,tb,float(1-tg/tb))
assert rows==3 and steps==3+5+6
print("Markov chain agrees")
print("CHECK PASSED")

"""Sections 7 and 8, exact fractions: the Poisson equation, 0<=Delta<=1, monotonicity, the gain formula, concavity,
supermodularity, greedy with all ties for two centres; and the ratio in section 8 for 1<=a<b<=16, s<=60. A test, not the proof."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from fractions import Fraction as F
import random
random.seed(3)
def TD(al,be,a,b,N):
    D=[al*min(n,a) for n in range(N+1)];U=[be*min(N-n,b) for n in range(N+1)]
    p=[F(1)]
    for n in range(1,N+1): p.append(p[-1]*U[n-1]/D[n])
    s=sum(p);p=[x/s for x in p];T=sum(x*d for x,d in zip(p,D))
    De=[None];acc=F(0)
    for n in range(1,N+1): acc+=p[n-1]*(T-D[n-1]);De.append(acc/(p[n]*D[n]))
    for n in range(N+1):
        assert T==(D[n]*(1-De[n]) if n else 0)+(U[n]*De[n+1] if n<N else 0)
    return T,De[1:],p
cnt=0
for _ in range(60):
    N=random.randint(1,14);al,be=F(random.randint(1,20)),F(random.randint(1,20))
    X=random.randint(3,7);t={(a,b):TD(al,be,a,b,N) for a in range(1,X+3) for b in range(1,X+3)}
    for a in range(1,X+1):
        for b in range(1,X+1):
            T,d,p=t[a,b];assert all(0<=x<=1 for x in d) and all(x>=y for x,y in zip(d,d[1:]))
            assert all(x<=y for x,y in zip(t[a,b+1][1],d)) and all(x>=y for x,y in zip(t[a+1,b][1],d))
            g=lambda i,j:t[i,j][0]
            assert g(a+2,b)-g(a+1,b)<=g(a+1,b)-g(a,b) and g(a,b+2)-g(a,b+1)<=g(a,b+1)-g(a,b)
            assert g(a+1,b+1)-g(a,b+1)>=g(a+1,b)-g(a,b)
            q=t[a+1,b][2];assert g(a+1,b)-g(a,b)==al*sum(q[n]*(1-d[n-1]) for n in range(a+1,N+1))
            cnt+=1
    # greedy with all ties
    S={(1,1)}
    for C in range(3,X+3):
        S2=set()
        for a,b in S:
            m=max(g(a+1,b),g(a,b+1));S2|={c for c in((a+1,b),(a,b+1)) if g(*c)==m}
        S=S2;best=max(g(i,C-i) for i in range(1,C));assert all(g(*c)==best for c in S)
assert cnt==1904,cnt
print('two-centre checks',cnt)
def f(c,n):
    v=[F(1)]
    for k in range(1,n+1): v.append(v[-1]/min(k,c))
    return v
S=60;fs={c:f(c,S) for c in range(1,18)}
cv=lambda x,y:[sum(x[j]*y[s-j] for j in range(s+1)) for s in range(S+1)]
pairs=0
for a in range(1,16):
    for b in range(a+1,17):
        A=cv(fs[a+1],fs[b]);B=cv(fs[a],fs[b+1]);r=[y/x for x,y in zip(A,B)]
        assert all(x<=y for x,y in zip(r,r[1:])) and all(x==1 for x in r[:a+1]) and r[a+1]>1; pairs+=1
assert pairs==120
print('ratio monotone a<b<=16, s<=60; first change at s=a+1')
print('CHECK PASSED')

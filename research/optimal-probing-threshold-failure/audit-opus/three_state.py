"""Exact check of the three-state example in EXTENSION.md, section 2. Fractions only.
Savings form at alpha=1/2: a success at age T saves 2T. No harvesting (dry), E=3, so there is at most one send."""
from fractions import Fraction as F
from itertools import combinations
P=[[F(a,10) for a in r] for r in [(8,2,0),(1,1,8),(0,1,9)]]; p=[F(2,5),F(1,2),F(9,10)]; R=range(3)
assert all(sum(r)==1 for r in P)
assert all(sum(P[i][k:])<=sum(P[i+1][k:]) for i in (0,1) for k in R), 'not stochastically increasing'
assert all(P[i][a]*P[j][b]>=P[i][b]*P[j][a] for i,j in combinations(R,2) for a,b in combinations(R,2)), 'not TP2'
assert P[0][1]*P[1][2]*P[2][0]==P[0][2]*P[2][1]*P[1][0]            # Kolmogorov cycle test
mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in R) for j in R] for i in R]
Q=[None,P]
for _ in range(12): Q.append(mul(Q[-1],P))
mean=lambda n,c:sum(Q[n][c][j]*p[j] for j in R); a=F(1,2)
def skip(T,c,N=10):    # battery 2 afterwards: probe and send once, n slots later. n>N gives less than the tail
    v=max(a**n*2*(T+n)*mean(n,c) for n in range(1,N+1)); assert v>=a**(N+1)*2*(T+N+1); return v
send=lambda T,c:2*T*p[c]
after=lambda T,c:max(skip(T,c),send(T,c))
probe=lambda T,c,k:sum(Q[k][c][j]*after(T,j) for j in R)
wait=max(a**n*probe(2+n,0,1+n) for n in range(1,11)); assert wait>=a**11*2*13
g=(probe(2,0,1)-wait, send(2,0)-skip(2,0), skip(2,1)-send(2,1))
print('savings: probe',probe(2,0,1),' wait',wait,'| low: send',send(2,0),'skip',skip(2,0),'| middle: send',send(2,1),'skip',skip(2,1))
print('gaps probe-wait, low sends, middle skips:',*g); assert g==(F(313,1250),F(17,50),F(43,100))
print('ACCEPT: all three signs persist for every h21 <',min(g)/10)

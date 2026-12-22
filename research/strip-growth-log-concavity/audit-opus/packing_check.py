"""Referee check 3. Identity (2)-(3), Theorem 2 with the lower bound in (5), on random rooted multigraphs.
Tutte values by deletion-contraction, own code. Then h_ij >= 0 from (9) on grids."""
import random
from fractions import Fraction as Q
from itertools import combinations
from math import log,prod
from grids import table
random.seed(11)
def conn(V,E):
    V=set(V);s={next(iter(V))};g=1
    while g:
        g=0
        for a,b in E:
            if (a in s)!=(b in s):s|={a,b};g=1
    return s==V
def T(V,E,X,Y):
    """connected multigraph, list of edges, loops allowed"""
    E=list(E);l=sum(a==b for a,b in E);E=[e for e in E if e[0]!=e[1]]
    if not E:return Y**l
    a,b=E[0];R=E[1:]
    c=T([v for v in V if v!=b],[tuple(a if z==b else z for z in e) for e in R],X,Y)
    return Y**l*((c+T(V,R,X,Y)) if conn(V,R) else X*c)
def run(n,E0,x,y):
    q=(x-1)*(y-1);V=range(1,n+1);d=[0]+[sum(v in e for e in E0) for v in V]
    b=[None]+[sum(x**k for k in range(d[v]))+y-1 for v in V]
    H=[e for e in E0 if 0 not in e];P=[]
    for r in range(1,len(H)+1):
        for B in combinations(range(len(H)),r):
            B=[H[i] for i in B];U=sorted({v for e in B for v in e})
            if not conn(U,B):continue
            k=len(U);v=x-1
            w=(q-1)*v**(k-2)*y**(k-1) if r==k-1 else (q-1)*v**(r-k)*x**(k-1)*T(U,B,v*y/x,1+x)
            P.append((frozenset(U),w))
    F={}
    for m in range(1<<n):
        S=frozenset(v for v in V if m>>(v-1)&1)
        if not S:F[S]=Q(1);continue
        i=min(S)
        F[S]=b[i]*F[S-{i}]+sum(w*F[S-U] for U,w in P if i in U and U<=S)
        ES=[tuple(z if z in S else 0 for z in e) for e in E0 if set(e)&S]
        e=sum(set(z)<=S for z in H)
        t=T([0,*S],ES,y,x)
        assert F[S]==x**e*t,(S,F[S],t)
        if q<=1 and (y>0 or bridgeless(n,E0)):assert t>0
    if q<=1 and (y>0 or bridgeless(n,E0)):
        for U in F:
            if len(U)<2:continue
            c=-sum((-1)**(len(U)-r)*(log(F[frozenset(W)].numerator)-log(F[frozenset(W)].denominator)) for r in range(len(U)+1) for W in combinations(U,r))
            low=float(sum(-w for B,w in P if B==U)/prod(b[i] for i in U))
            assert low>=0 and c>=low-1e-9,(U,c,low)
        return 1
    return 0
def bridgeless(n,E):return all(conn(range(n+1),E[:i]+E[i+1:]) for i in range(len(E)))
N=L=0
vals=[(1,0),(2,0),(1,1),(1,2),(2,1),(2,2),(3,2),(Q(3,2),Q(5,2)),(5,0),(5,Q(9,8)),(Q(11,10),7),(1,Q(1,9)),(7,Q(1,9)),(Q(4,3),4),(Q(4,3),Q(39,10))]
for trial in range(60):
    n=random.choice([2,3,4,4,5])
    while 1:
        E=[tuple(sorted(random.sample(range(n+1),2))) for _ in range(random.randint(n+1,9))]
        if conn(range(n+1),E):break
    for x,y in vals:L+=run(n,E,Q(x),Q(y));N+=1
print('identity (3) on all subsets:',N,'graph/point pairs; (5) coefficient bounds on',L)
mn=9
for x,y in [(1,0),(2,0),(1,1),(2,1),(1,2),(3,Q(1,2)),(Q(3,2),2),(5,Q(6,5)),(1,Q(1,10))]:
    x,y=Q(x),Q(y);A=[None]+[table(w,7,x,y) for w in range(1,8)]
    l=lambda a,s:log(A[a+1][s].numerator)-log(A[a+1][s].denominator)
    B=x+x*x+x**3+y
    for i in range(1,6):
        for j in range(1,6):
            # mixed second difference in both directions at (i-1,j-1) needs indices>=0: use R differences
            R=lambda a,s:l(a,s)+l(a-1,s-1)-l(a-1,s)-l(a,s-1)
            G=lambda a,s:R(a,s) if a and s else float('nan')
            if i>1 and j>1: h=-(R(i,j)-R(i-1,j)-R(i,j-1)+R(i-1,j-1));
            elif i>1: h=-(R(i,1)-R(i-1,1))
            elif j>1: h=-(R(1,j)-R(1,j-1))
            else: h=log(float(B/x**2))-R(1,1)
            assert h>-1e-9,(x,y,i,j,h)
print('h_ij>=0 on 1<=i,j<=5 at 9 points')

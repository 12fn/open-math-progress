# Hill climbing started AT the sharp family (ratio already near 3/2), exact integers: ultrametrics, line metrics, circle resistance, classes, product sandwich, all with masses, and general metrics (short-path closure).
import random,sys
from fractions import Fraction as Q
from classes import KR,scale
R=random.Random(int(sys.argv[1]))
def ultraclose(D):
    n=len(D)
    for k in range(n):
        for i in range(n):
            for j in range(n):D[i][j]=min(D[i][j],max(D[i][k],D[k][j]))
    return D
def metclose(D):
    n=len(D)
    for k in range(n):
        for i in range(n):
            for j in range(n):D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    return D
def build(kind,P,n):
    if kind in('ultra','metric'):
        D=[[0 if i==j else P[max(i,j)][min(i,j)] for j in range(n)] for i in range(n)];return ultraclose(D) if kind=='ultra' else metclose(D)
    if kind=='line':return [[abs(a-b) for b in P] for a in P]
    if kind=='circle':N=10007;return [[abs(a-b)*(N-abs(a-b)) for b in P] for a in P]
    if kind=='class':return [[int(a!=b) for b in P] for a in P]
def move(kind,P,n):
    if kind in('ultra','metric'):
        P=[r[:] for r in P];i=R.randrange(1,n);j=R.randrange(i);P[i][j]=R.choice([0,1,1000,2000,max(0,P[i][j]+R.randrange(-200,201)),R.randrange(2001)]);return P
    P=P[:];i=R.randrange(n)
    P[i]=R.randrange(3) if kind=='class' else min(10006,max(0,R.choice([0,1000,P[i]+R.randrange(-100,101),R.randrange(10007)])));return P
for kind in('ultra','line','circle','class','metric'):
    best=Q(0);cnt=0
    for rep in range(12):
        m0=R.randrange(3,9);n=2*m0+2;new=[n-1]+[v for r in range(m0) for v in(2*r+2,2*r+1)]+[0];old=list(range(n));m=[1]*n
        P=[[1000*((i-j)%2) for j in range(i)] for i in range(n)] if kind in('ultra','metric') else [(i%2)*(1 if kind=='class' else 1000) for i in range(n)]
        k,r=KR(scale(build(kind,P,n),m),old,new);cur=Q(k,r)
        for _ in range(1200):
            N,M,P1=new[:],m[:],P
            for _ in range(R.choice([1,1,2])):
                t=R.random()
                if t<.35:i=N.pop(R.randrange(n));N.insert(R.randrange(n),i)
                elif t<.65:i=R.randrange(n);M[i]=max(0,R.choice([M[i]*2,M[i]//2,M[i]+1,M[i]-1]))
                else:P1=move(kind,P1,n)
            k,r=KR(scale(build(kind,P1,n),M),old,N);cnt+=1;assert 2*k<=3*r,(kind,P1,M,N)
            if r and Q(k,r)>=cur-Q(R.randrange(3),400):cur=Q(k,r);new,m,P=N,M,P1;best=max(best,cur)
    print(kind,cnt,'largest K/R',float(best),flush=True)

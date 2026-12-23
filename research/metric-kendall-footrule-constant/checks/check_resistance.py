# Exact rational tests (not a proof) of special-classes.md, sections 1 and 3: the formula for the inverse of a resistance matrix,
# property (S), the bound (9) and K<=3R/2. On lines also K <= R + J, where J integrates the distance between the two prefix vectors. Standard library only.
import random
from fractions import Fraction as Q
rng=random.Random(20261222)
def inv(A):
    n=len(A);M=[list(map(Q,r))+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0);M[c],M[p]=M[p],M[c]
        z=M[c][c];M[c]=[x/z for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                z=M[r][c];M[r]=[x-z*y for x,y in zip(M[r],M[c])]
    return [r[n:] for r in M]
def network(n,kind):
    c=[[Q(0)]*n for _ in range(n)]
    def e(i,j,v):c[i][j]=c[j][i]=Q(v)
    if kind=='path':
        for i in range(n-1):e(i,i+1,Q(rng.randint(1,9),rng.randint(1,9)))
    if kind=='cycle':
        v=Q(rng.randint(1,9),rng.randint(1,9))
        for i in range(n):e(i,(i+1)%n,v)
    if kind=='random':
        for i in range(n):
            for j in range(i):
                if j==i-1 or rng.random()<.6:e(i,j,Q(rng.randint(1,9),rng.randint(1,9)))
    L=[[-c[i][j] if i!=j else sum(c[i]) for j in range(n)] for i in range(n)]
    G=inv([[L[i][j]+1 for j in range(n)] for i in range(n)])  # (L+J)^-1, same resistances as L^+
    R=[[G[i][i]+G[j][j]-2*G[i][j] for j in range(n)] for i in range(n)]
    tau=[2-sum(c[i][k]*R[i][k] for k in range(n)) for i in range(n)]
    rho=sum(R[0][k]*tau[k] for k in range(n))
    assert sum(tau)==2 and all(sum(R[i][k]*tau[k] for k in range(n))==rho for i in range(n)) and rho>0
    H=inv(R)
    assert all(H[i][j]==-L[i][j]/2+tau[i]*tau[j]/(2*rho) for i in range(n) for j in range(n))
    return R,tau
def propS(R):
    n=len(R);j=rng.randrange(n);k=rng.choice([x for x in range(n) if x!=j])
    u=[Q(rng.randint(-5,5)) for _ in range(n)];u[k]=0
    u[k]=-sum(R[j][i]*u[i] for i in range(n))/R[j][k]
    F=[sum(R[i][l]*u[l] for l in range(n)) for i in range(n)];assert F[j]==0
    return sum(R[j][i]*u[i] for i in range(n) if F[i]>0)
def order(R,line=False):
    m=rng.randint(2,9);loc=[rng.randrange(len(R)) for _ in range(m)];w=[Q(rng.randint(1,6)) for _ in range(m)]
    new=list(range(m));rng.shuffle(new);pos=[0]*m
    for t,i in enumerate(new):pos[i]=t
    d=lambda i,j:R[loc[i]][loc[j]]
    A=[[Q(0)] for _ in range(m)];B=[[Q(0)] for _ in range(m)]
    for i in range(m):
        for k in range(m):A[i].append(A[i][-1]+w[k]*d(i,k));B[i].append(B[i][-1]+w[new[k]]*d(i,new[k]))
    b=[w[i]*(B[i][pos[i]]-A[i][i]) for i in range(m)];Rr=sum(map(abs,b));K=M=Q(0)
    for i in range(m):
        for j in range(m):
            c=w[i]*w[j]*d(i,j)
            if i<j and pos[i]>pos[j]:K+=c
            if c>0:
                h=min(c,max(Q(0),w[i]*(A[i][j+1]-B[i][pos[i]])));g=min(c,max(Q(0),w[j]*(B[j][pos[i]+1]-A[j][j])))
                M+=h*g/c
    assert K<=Rr+M
    J=None
    if line: # exact J on a line: integrate |prefix mass difference| gap by gap
        J=Q(0)
        for z in range(len(R)-1):
            f=lambda seq:[(w[i],loc[i]<=z) for i in seq]
            p,q=f(range(m)),f(new);cuts={Q(0)}
            for s in(p,q):
                t=Q(0)
                for a,_ in s:t+=a;cuts.add(t)
            cuts=sorted(cuts)
            def val(s,t):
                r=Q(0)
                for a,x in s:
                    y=min(a,t);r+=y if x else 0;t-=y
                return r
            for s,t in zip(cuts,cuts[1:]):
                x=val(p,s)-val(q,s);y=val(p,t)-val(q,t)
                J+=R[z][z+1]*(t-s)*((abs(x)+abs(y))/2 if x*y>=0 else (x*x+y*y)/(2*(abs(x)+abs(y))))
        assert K<=Rr+J and M<=J
    return K,M,Rr,J
nS=no=0;best=Q(0);bj=Q(0)
for _ in range(1500):
    kind=rng.choice(['path','path','cycle','random']);n=rng.randint(3 if kind=='cycle' else 2,6)
    R,tau=network(n,kind)
    if min(tau)<0:continue
    for _ in range(6):assert propS(R)<=0;nS+=1
    for _ in range(4):
        K,M,r,J=order(R,kind=='path');no+=1
        assert 2*M<=r and 2*K<=3*r
        if r:best=max(best,K/r);bj=max(bj,(J or 0)/r)
print('identity ok; property (S) cases',nS,'; order cases',no,'; max K/R',float(best),'; max J/R on lines',float(bj))

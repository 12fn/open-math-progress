# check potential proof of K<=T_slot: identity and each step inequality, exact ints
import random
from itertools import permutations, combinations
def rmetric(n,rng):
    m=rng.randrange(3)
    if m==0:
        d=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2): d[i][j]=d[j][i]=rng.choice([0,1,1,2,5,30,100])
        for k in range(n):
            for i in range(n):
                for j in range(n): d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    elif m==1:
        d=[[0]*n for _ in range(n)]
        for i,j in combinations(range(n),2): d[i][j]=d[j][i]=rng.randint(50,100)
    else:
        c=[rng.randrange(2) for _ in range(n)]; q=rng.choice([1,3,50]); d=[[0 if i==j else (1 if c[i]==c[j] else q) for j in range(n)] for i in range(n)]
    return d
def run(s,d):
    n=len(s); o=[0]*n
    for i,x in enumerate(s): o[x-1]=i
    s=[x-1 for x in s]; K=sum(d[i][j] for i,j in combinations(range(n),2) if s[i]>s[j])
    T=0
    for i in range(n):
        rng=range(i,s[i]) if s[i]>i else range(s[i]+1,i+1)
        if s[i]!=i: T+=sum(d[i][o[x]] for x in rng)
    psi=lambda R,L: sum(d[R[a]][L[b]] for b in range(len(L)) for a in range(min(b,len(R))))
    R=[];L=[];tot=0
    for x in range(n):
        p,q=x,o[x]
        if p==q: continue
        old=psi(R,L); g=0
        pr=s[p]>p; qr=s[q]>q
        if pr and not qr: g=-sum(d[q][r] for r in R)-d[p][q]; R=R+[p];L=L+[q]
        elif pr and qr:
            k=R.index(q); g=-sum(d[q][r] for r in R[k+1:])-d[p][q]; R=R[:k]+R[k+1:]+[p]
        elif not pr and not qr:
            k=L.index(p); g=sum(d[p][r]-d[q][r] for r in R)-sum(d[p][l] for l in L[k+1:])-d[p][q]; L=L[:k]+L[k+1:]+[q]
        else:
            j=R.index(q);k=L.index(p); g=sum(d[p][r] for r in R if r!=q)-sum(d[q][r] for r in R[j+1:])-sum(d[p][l] for l in L[k+1:])
            R=R[:j]+R[j+1:];L=L[:k]+L[k+1:]
        assert len(R)==len(L)
        assert g+psi(R,L)-old<=0,(s,d,x)
        tot+=g
    assert not R and not L and tot==K-T,(s,tot,K-T)
rng=random.Random(5); c=0
for n in range(1,8):
    for s in permutations(range(1,n+1)):
        for _ in range(6 if n<7 else 3): run(s,rmetric(n,rng)); c+=1
for _ in range(20000):
    n=rng.randint(8,14); s=list(range(1,n+1)); rng.shuffle(s); run(s,rmetric(n,rng)); c+=1
print('ok',c)

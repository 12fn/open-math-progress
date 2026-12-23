"""Rank of the coefficient map from determinants, used by cross_check.py.  Output compartment 0, every compartment can reach it.
Generic Jacobian rank mod 2^31-1; every parameter enters affinely, so exact differences give derivatives."""
import random
p=2**31-1; random.seed(5)
def det(M):
    M=[r[:] for r in M]; n=len(M); d=1
    for c in range(n):
        k=next((r for r in range(c,n) if M[r][c]%p),None)
        if k is None: return 0
        if k!=c: M[c],M[k]=M[k],M[c]; d=-d
        d=d*M[c][c]%p; iv=pow(M[c][c],-1,p)
        for r in range(c+1,n):
            f=M[r][c]*iv%p
            if f: M[r]=[(x-f*y)%p for x,y in zip(M[r],M[c])]
    return d%p
def rank(R):
    R=[r[:] for r in R]; rk=0
    for c in range(len(R[0])):
        k=next((i for i in range(rk,len(R)) if R[i][c]%p),None)
        if k is None: continue
        R[rk],R[k]=R[k],R[rk]; iv=pow(R[rk][c],-1,p)
        for i in range(rk+1,len(R)):
            f=R[i][c]*iv%p
            if f: R[i]=[(x-f*y)%p for x,y in zip(R[i],R[rk])]
        rk+=1
        if rk==len(R): break
    return rk
def dim(n,E,In,L):
    pr=[('e',j,i) for j,i in E]+[('l',j,j) for j in L]; v=[random.randrange(1,p) for _ in pr]
    def F(v):
        A=[[0]*n for _ in range(n)]
        for (t,j,i),x in zip(pr,v):
            A[j][j]=(A[j][j]-x)%p
            if t=='e': A[i][j]=(A[i][j]+x)%p
        out=[]
        for s in range(1,n+1):
            M=[[(s*(i==j)-A[i][j])%p for j in range(n)] for i in range(n)]; out.append(det(M))
            for i in In: out.append(det([[M[r][c] for c in range(n) if c!=0] for r in range(n) if r!=i]) if n>1 else 1)
        return out
    f0=F(v); J=[]
    for k in range(len(pr)):
        w=v[:]; w[k]+=1; J.append([(a-b)%p for a,b in zip(F(w),f0)])
    return rank(J)
def outconn(n,E):
    S={0}; ch=True
    while ch:
        ch=False
        for j,i in E:
            if i in S and j not in S: S.add(j); ch=True
    return len(S)==n

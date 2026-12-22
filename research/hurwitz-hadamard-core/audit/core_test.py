"""Referee's own code. No author file read or imported."""
import itertools, random, sys
from fractions import Fraction as F
from math import prod
random.seed(91)
def det(M):
    n=len(M)
    if n==0: return 1
    if n==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n) if M[0][j]!=0)
def minors(M):
    n=len(M)
    for k in range(1,n+1):
        for R in itertools.combinations(range(n),k):
            for C in itertools.combinations(range(n),k):
                yield R,C,det([[M[i][j] for j in C] for i in R])
def TN(M): return all(m>=0 for _,_,m in minors(M))
def had(A,B): return [[x*y for x,y in zip(r,s)] for r,s in zip(A,B)]
def hurwitz(co):  # descending coeffs a0..an ; entry (i,j) = co[2j-i] (1-based)
    n=len(co)-1
    return [[co[2*j-i] if 0<=2*j-i<=n else 0 for j in range(1,n+1)] for i in range(1,n+1)]
def lead(M,k): return [r[:k] for r in M[:k]]
def stable(co):
    H=hurwitz(co); return all(det(lead(H,k))>0 for k in range(1,len(H)+1))
def rnd_tn(n,sparse):  # product of nonneg bidiagonals and diagonal
    M=[[int(i==j) for j in range(n)] for i in range(n)]
    def mul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    for _ in range(random.randint(n-1,2*n)):
        E=[[int(i==j) for j in range(n)] for i in range(n)]
        up=random.random()<.5
        for i in range(n-1):
            v=0 if random.random()<sparse else F(random.choice([1,1,1,2,5,30,1000]),random.choice([1,1,1,3,20]))
            if up:E[i][i+1]=v
            else:E[i+1][i]=v
        for i in range(n):
            if random.random()<.12:E[i][i]=0
        M=mul(M,E)
    return M
if __name__=="__main__":
    p=[1,1,5,4,5,2]; H=hurwitz(p)
    print("H=",H,"lead dets",[det(lead(H,k)) for k in range(1,6)],"H TN",TN(H))
    V1=[[1,1,0,0],[1,1,1,1],[1,1,1,1],[1,1,1,1]]; V5=[[1,1,0,0],[1,1,1,1],[1,1,1,1],[0,0,1,1]]
    T=lead(H,4)
    print("V1,V5 TN",TN(V1),TN(V5),"dets",det(lead(had(T,V1),3)),det(had(T,V1)),det(had(T,V5)))
    import numpy as np; print("roots",np.roots(p))
    # all 0/1 TN 4x4
    masks=[]
    for bits in range(1<<16):
        M=[[bits>>(4*i+j)&1 for j in range(4)] for i in range(4)]
        ok=all(M[i][j]*M[k][l]>=M[i][l]*M[k][j] for i in range(4) for k in range(i+1,4) for j in range(4) for l in range(j+1,4))
        if ok and TN(M): masks.append(M)
    print("0/1 TN 4x4:",len(masks))
    # census
    st=fail=f3=eq=f3only=0
    for co in itertools.product(range(1,9),repeat=5):
        a,b,c,d,e=co
        q=[1,*co]
        D2=a*b-c
        if D2<=0: continue
        if not stable(q): continue
        st+=1
        l=D2*(c*d-b*e); r=a*a*d*d
        fail+=l<r; eq+=l==r
        x3 = det([[a,c,0],[1,b,d],[0,a,c]])<0
        f3+=x3; f3only+= x3 and not l<r
    print("census stable",st,"fail",fail,"fail3",f3,"(of which block4 ok:",f3only,") equality",eq)
    # random stable quintics: product of stable factors
    pool=[rnd_tn(4,.35) for _ in range(1500)]
    assert all(TN(B) for B in pool[:200])
    N=int(sys.argv[1]); cnt={}
    for t in range(N):
        f=lambda:F(random.choice([1,2,3,5,8,13,40,100]),random.choice([1,2,7,20,50]))
        def pm(u,v):
            o=[0]*(len(u)+len(v)-1)
            for i,x in enumerate(u):
                for j,y in enumerate(v): o[i+j]+=x*y
            return o
        q=pm(pm([1,f()],[1,f(),f()]),[1,f(),f()])
        assert stable(q)
        _,a,b,c,d,e=q
        pred=(a*b-c)*(c*d-b*e)>=a*a*d*d
        T=lead(hurwitz(q),4)
        inc=all(TN(had(T,m)) for m in masks) if t<N//4 else None
        rn=True
        for B in random.sample(pool,60)+[V1,V5]:
            if not TN(had(T,B)): rn=False;break
        cnt[(pred,inc,rn)]=cnt.get((pred,inc,rn),0)+1
        if pred and (inc is False or not rn): print("DISAGREE",q)
        if not pred and rn: print("DISAGREE fail not seen",q)
    print("(predicted in core, passes all 0/1 TN, passes random TN+V1,V5):",cnt)

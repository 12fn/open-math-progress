"""Small-order diagnostics for the original real support argument."""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from random import Random
from math import comb, prod
from collections import Counter
from fractions import Fraction

def alpha(row,b,c,d):
    n=len(row)
    return 1 if (row.index(c)-row.index(b))%n < (row.index(d)-row.index(b))%n else -1

def local(R,Q):
    A,B,F,D = [(-1)**i*alpha(R[v],*(x for x in Q if x!=v)) for i,v in enumerate(Q)]
    return (A+B-F-D,-A+B-F+D,A-B-F+D)

def score(R,V):
    S=Counter(sum(x!=0 for x in local(R,Q)) for Q in combinations(V,4))
    return S[1],S[3]

def plant(n):
    R=[]
    for i in range(n):
        B=[(i+x)%n for x in range(1,n)]
        R.append([j for j in B if (i+j)%n<n//2]+[j for j in B[::-1] if (i+j)%n>=n//2])
    return R

@lru_cache(None)
def row(n,a,b,c,d):
    def mon(x,y):
        return [x**p*y**q+(x**q*y**p if p!=q else 0)
                for p,q in combinations_with_replacement(range(n//2-1),2)]
    return [x*y for x in mon(a,b) for y in mon(c,d)]

def rank(rows):
    p=1000003
    piv={}
    for z in rows:
        v=[x%p for x in z]
        for i in range(len(v)):
            if not v[i]:continue
            if i not in piv:
                t=pow(v[i],-1,p)
                piv[i]=[x*t%p for x in v]
                break
            v=[(x-v[i]*y)%p for x,y in zip(v,piv[i])]
    return len(piv)

def check(R,V):
    n=len(V)
    Z=comb(n//2,2)**2
    W=[(-1)**(n-1-i)*comb(n-1,i) for i in range(n)]
    pos=[]; trim=[]; diag=[0]*Z; cut=[0]*Z
    C,U=score(R,V)
    for Q in combinations(range(n),4):
        i,j,k,l=Q
        values=local(R,[V[t] for t in Q])
        for idx,((a,b,c,d),L) in enumerate(zip([(i,j,k,l),(i,k,j,l),(i,l,j,k)],values)):
            if not L:continue
            mu=-L*prod(W[x] for x in Q)*prod(x-y for x,y in combinations((a,b,c,d),2))
            e=row(n,a,b,c,d)
            f=row(n,c,d,a,b)
            pos.append(e if mu>0 else f)
            keep=abs(L)==4 or idx==0
            if keep:trim.append(pos[-1])
            for h,(x,y) in enumerate(zip(e,f)):
                val=mu*(x*x-y*y)
                diag[h]+=val
                if keep:cut[h]+=val
    assert len(pos)==C+3*U and len(trim)==C+U
    assert not any(diag) and rank(pos)==Z
    return len(pos)-Z, U, rank(trim)<Z, any(cut)

if __name__=='__main__':
    rng=Random(89371)
    for n in range(5,10):
        V=list(range(n))
        z=prod((n-i)//2 for i in range(4))//4
        A=plant(n)
        assert score(A,V)==(z,0)
        samples={'plant':[A],'swap':[],'random':[]}
        for i in V:
            for j in range(n-1):
                R=[r[:] for r in A]
                R[i][j],R[i][j-1]=R[i][j-1],R[i][j]
                samples['swap'].append(R)
        for _ in range(40):
            samples['random'].append([rng.sample([j for j in V if j!=i],n-1) for i in V])
        for label,group in samples.items():
            subs=[V] if n%2 else [V[:i]+V[i+1:] for i in V]
            D=[check(R,X) for R in group for X in subs]
            S=[score(R,V) for R in group]
            ratio=max((Fraction(z-c,u) for c,u in S if u),default=None)
            gaps=[d[0] for d in D]
            print(n,label,len(D),min(gaps),max(gaps),gaps.count(0),
                  sum(u>0 for _,u,_,_ in D),sum(f for _,_,f,_ in D),sum(f for _,_,_,f in D),ratio)

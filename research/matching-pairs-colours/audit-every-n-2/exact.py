# own program from the definition (written before opening the authors' programs)
# state (L,R,turn): sets of colours seen on each side, disjoint; exact fractions
from fractions import Fraction as F
from itertools import product
import sys
def law(p):
    N=len(p); memo={}
    masks=range(1<<N)
    pm=[sum((p[i] for i in range(N) if m>>i&1),p[0]*0) for m in masks]
    def f(L,R):
        # returns (fl,fr) vectors: next draw left / next draw right
        if (L,R) in memo: return memo[L,R]
        a=[p[0]*0]*N; b=[p[0]*0]*N
        for i in range(N):
            if p[i]==0: continue
            bit=1<<i
            if R&bit: a[i]+=p[i]
            elif not L&bit:
                g=f(L|bit,R)[1]
                for j in range(N): a[j]+=p[i]*g[j]
            if L&bit: b[i]+=p[i]
            elif not R&bit:
                g=f(L,R|bit)[0]
                for j in range(N): b[j]+=p[i]*g[j]
        # fl=a+pL fr ; fr=b+pR fl
        det=1-pm[L]*pm[R]
        if det==0:
            r=(a,b)
        else:
            fl=[(a[j]+pm[L]*b[j])/det for j in range(N)]
            fr=[(b[j]+pm[R]*a[j])/det for j in range(N)]
            r=(fl,fr)
        memo[L,R]=r; return r
    return f(0,0)[0]
def D(p):
    Y=law(p); s2=sum(a*a for a in p)
    X=[a*a/s2 for a in p]
    return sum(max(x-y,0) for x,y in zip(X,Y)),X,Y
if __name__=="__main__":
    def parts(tot,k,mx):
        if k==0:
            if tot==0: yield ()
            return
        for a in range(min(tot,mx),-1,-1):
            if a*k<tot: break
            for r in parts(tot-a,k-1,a): yield (a,)+r
    for n,den in ((1,120),(2,60),(3,30),(4,16)):
        res=[]
        multi=0
        for t in parts(den,n+1,den-1):
            d,X,Y=D([F(a,den) for a in t])
            assert sum(Y)==1
            if d>0:
                S=[i for i in range(n+1) if X[i]>Y[i]]
                if len(S)>1: multi+=1
            res.append((d,t))
        res.sort(reverse=True)
        print(n,den,len(res),"sets with |S|>1:",multi)
        for d,t in res[:4]: print("   %.10f"%float(d),t, "p(n,x) form" if len(set(t[1:]))==1 or len(set(t[:-1]))==1 else "")

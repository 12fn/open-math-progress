# Referee: exact rational tests for result 3; distribution computed forward (not the paper's backward recurrence).
from fractions import Fraction as Fr
from functools import lru_cache
import itertools, math
def dist_E(n,R,W,r,w):
    st={(R,W,0):Fr(1)}
    for _ in range(n):
        nx={}
        for (a,b,x),pr in st.items():
            N=a+b
            if N==0:   # empty urn: no draw
                nx[(a,b,x)]=nx.get((a,b,x),0)+pr; continue
            for key,q in (((a,b-1,x+1),Fr(b,N)*w),((a,b,x+1),Fr(b,N)*(1-w)),((a-1,b,x),Fr(a,N)*r),((a,b,x),Fr(a,N)*(1-r))):
                if q: nx[key]=nx.get(key,0)+pr*q
        st=nx
    assert sum(st.values())==1
    return sum(x*p for (_,_,x),p in st.items())
memo={}
def E(n,R,W,r,w):
    if n==0 or R+W==0 or W==0: return Fr(0)
    k=(n,R,W,r,w)
    if k not in memo:
        N=R+W;p=Fr(W,N)
        v=p*(1+(w*E(n-1,R,W-1,r,w) if w else 0)+((1-w)*E(n-1,R,W,r,w) if w!=1 else 0))
        if R: v+=(1-p)*((r*E(n-1,R-1,W,r,w) if r else 0)+((1-r)*E(n-1,R,W,r,w) if r!=1 else 0))
        memo[k]=v
    return memo[k]
def beta(n,N): return sum(Fr(1,N+1-i) for i in range(n))
# published values: Table 2 (n=3,R=4,W=3) and Table 1
for r,w,t in [((2,3),(1,3),1.32786956),((1,3),(2,3),1.24396933),((4,5),(1,2),1.32394169),((1,2),(4,5),1.24781924),((1,10),(1,2),1.2362138),((1,2),(1,10),1.33580564)]:
    v=E(3,4,3,Fr(*r),Fr(*w)); assert v==dist_E(3,4,3,Fr(*r),Fr(*w)); print("Table 2",r,w,float(v),t,abs(float(v)-t)<1e-8)
grid=[Fr(0),Fr(1,7),Fr(1,2),Fr(9,10),Fr(1)]
nc=neq=nm=ncl=0
for n in range(1,9):
    for R in range(n,n+5):
        for W in range(n,n+5):
            N=R+W; lo=E(n,R,W,Fr(0),Fr(1)); hi=E(n,R,W,Fr(1),Fr(0))
            for r in grid:
                for w in grid:
                    e=E(n,R,W,r,w); nc+=1
                    if n<=4 and R<n+2 and W<n+2: assert e==dist_E(n,R,W,r,w)
                    a=E(n,R,W+1,r,w)-e; b=e-E(n,R+1,W,r,w); ncl+=1
                    assert 0<a<=beta(n,N)<1 and 0<b<=beta(n,N)
                    # exact recursion for a used in the proof
                    p=Fr(W,N);pp=Fr(W+1,N+1);s=pp-p
                    A=lambda x,y:E(n-1,x,y+1,r,w)-E(n-1,x,y,r,w); B=lambda x,y:E(n-1,x,y,r,w)-E(n-1,x+1,y,r,w)
                    assert a==p*(w*A(R,W-1)+(1-w)*A(R,W))+(1-pp)*(r*A(R-1,W)+(1-r)*A(R,W))+s*(1+(1-w)*A(R,W)-r*B(R-1,W))
                    assert lo<=e<=hi
                    if n>=2: assert (e==lo)==((r,w)==(0,1)) and (e==hi)==((r,w)==(1,0))
                    else: assert lo==e==hi; 
            for i in range(4):
                for w in grid:
                    x,y=E(n,R,W,grid[i],w),E(n,R,W,grid[i+1],w); u,v=E(n,R,W,w,grid[i]),E(n,R,W,w,grid[i+1]); nm+=1
                    assert (x<y and u>v) if n>=2 else (x==y and u==v)
print("claim+recursion cases",ncl,"conjecture cases",nc,"monotone in r and in w (strict for n>=2):",nm)
# outside the range n<=min(R,W)
def scan(f):
    out=[]
    for n in range(1,9):
        for R in range(1,9):
            for W in range(1,9):
                if n>min(R,W) and R+W>=n and f(n,R,W): out.append((n,R,W))
    return out
g=[Fr(0),Fr(1,2),Fr(1)]
bad=scan(lambda n,R,W: not all(E(n,R,W,Fr(0),Fr(1))<=E(n,R,W,r,w)<=E(n,R,W,Fr(1),Fr(0)) for r in g for w in g))
print("conjecture fails for min(R,W)<n<=R+W, n,R,W<=8:",len(bad),bad[:6])
b28=scan(lambda n,R,W: not all(E(n,R,W+1,r,w)>E(n,R,W,r,w) for r in g for w in g))
print("(28)-type inequality fails outside range:",len(b28),b28[:6])
# c(n,n,n)
import numpy as np
memo.clear()
def Efloat_all(M):   # E_{0,1}(n,n,n), n<=M ; draws: whites removed only: P(#white=j) forward for each n
    out=[]
    for n in M:
        pr=np.zeros(n+1);pr[0]=1; j=np.arange(n+1); pw=(n-j)/(2*n-j)
        for _ in range(n):
            q=pr*pw; pr=pr-q; pr[1:]+=q[:-1]
        out.append(2*float((pr*j).sum())/n)
    return out
ex=[2*E(n,n,n,Fr(0),Fr(1))/n for n in range(1,61)]
print("exact c decreasing n<=60:",all(x>y for x,y in zip(ex,ex[1:])),float(ex[1]),float(ex[9]))
fl=Efloat_all(range(1,1201)); print("float c decreasing n<=1200:",all(x>y for x,y in zip(fl,fl[1:])),"min gap",min(x-y for x,y in zip(fl,fl[1:])))
u=0.5
for _ in range(200): u=(u+math.exp(-u))/2
print("limit 2-2e^{-W(1)} =",2-2*u,"Table1:",Efloat_all([100,1000,10000]))

"""Theorem P and Lemma 6 (proof.md, section 15) on 2000 random networks, in exact fractions from TH = G(N-1)/G(N); all allocations
are listed. The workloads are fractions with small denominators, so that ties and near-ties are common. A test, not the proof."""
import sys, random, itertools
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
LIMIT=4        # the largest number of jobs for which a local optimum has to be best
from fractions import Fraction as F
rnd=random.Random(5); loc=lem=0; cnt={}
def con(a,b,N): return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]
def seq(r,c,N):
    a=[F(1)]
    for k in range(1,N+1): a.append(a[-1]*r/min(k,c))
    return a
def table(rs,N,X):
    M=len(rs); f=[[None]+[seq(r,c,N) for c in range(1,X+2)] for r in rs]; T={}
    def rec(i,left,c,g):
        if i==M-1: h=con(g,f[i][1+left],N); T[c+(1+left,)]=h[N-1]/h[N]; return
        for k in range(left+1): rec(i+1,left-k,c+(1+k,),con(g,f[i][1+k],N))
    rec(0,X,(),[F(1)]+[F(0)]*N); return T
def mv(c,i,j): z=list(c); z[i]+=1; z[j]-=1; return tuple(z)
for t in range(2000):
    N=rnd.choice([2,3,4,4,4,4,6,9]); M=rnd.choice([3,4,5]); X=rnd.randint(2,6 if M<5 else 4); q=rnd.choice([20,60,300])
    rs=[F(rnd.randint(1,q),rnd.randint(q//2,q)) for _ in range(M)]
    if rnd.random()<.3: rs[1]=rs[0]
    T=table(rs,N,X); best=max(T.values())
    for c in T:
        for i in range(M):
            for j in range(M):
                if i!=j and rs[i]<=rs[j] and c[j]==1 and c[i]>=2:
                    a,b=T[mv(c,j,i)],T[c]; assert a>=b and (a>b or rs[i]==rs[j] and c[i]==2); lem+=1
        if N<=LIMIT and all(T[mv(c,i,j)]<=T[c] for i in range(M) for j in range(M) if i!=j and c[j]>1): loc+=1; assert T[c]==best,("a local optimum that is not best",N,c)
assert (loc,lem)==(2099,131609),(loc,lem)
print("2000 networks; local optima with N<=4:",loc,"all best; moves of Lemma 6:",lem)
print("CHECK PASSED")

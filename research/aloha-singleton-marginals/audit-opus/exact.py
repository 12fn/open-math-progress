"""Own numerics. (A) rigorous two-sided brackets for the stationary P(users 1..m silent) by exact
pmf propagation: empty start gives an upper bound, independent-stationary start a lower bound.
Truncation at L reported by overflow mass. (B) exact rational lower bounds. (C) m=3 test of (5)."""
import numpy as np, itertools
from fractions import Fraction as F
def onestat(a,p,L):
    r=p/2; z=1-a/r; q=np.zeros(L); q[0]=z; q[1]=a*z/(r*(1-a)); rho=a*(1-r)/(r*(1-a))
    for k in range(2,L): q[k]=q[k-1]*rho
    return q
def M(a,sv,L):              # one user kernel (row state -> col state) with success prob sv
    K=np.zeros((L,L)); lost=0
    for q in range(L):
        for s,ps in ((0,1-sv),(1,sv)):
            for A,pa in ((0,1-a),(1,a)):
                n=max(q-s,0)+A
                K[q,min(n,L-1)]+=ps*pa
    return K
def step(P,Ks,eps):
    m=P.ndim; out=0
    for u in itertools.product((0,1),repeat=m):
        w=2.0**-m*(1+eps*np.prod([2*x-1 for x in u]))
        if w==0: continue
        X=P
        for i in range(m):
            X=np.moveaxis(np.tensordot(X,Ks[i][u[i]],axes=(i,0)),-1,i)
        out=out+w*X
    return out
def silent(P,p):
    X=P
    for i in range(P.ndim-1,-1,-1):
        f=1-p[i]*(np.arange(P.shape[i])>0); X=X@f if X.ndim==i+1 else X
    return float(X)
def run(a,p,eps,L,T):
    m=len(a); Ks=[(M(a[i],0,L),M(a[i],p[i],L)) for i in range(m)]
    lo=onestat(a[0],p[0],L)
    for i in range(1,m): lo=np.multiply.outer(lo,onestat(a[i],p[i],L))
    hi=np.zeros((L,)*m); hi[(0,)*m]=1
    for t in range(T):
        lo=step(lo,Ks,eps); hi=step(hi,Ks,eps)
        if t==0: one=silent(lo,p)
    edge=max(np.take(lo,L-1,i).sum() for i in range(m))
    return one,silent(lo,p),silent(hi,p),edge
def bound(a,p,eps):         # (silent product, bound (5) without c)
    b=1;g=1
    for ai,pi in zip(a,p):
        r=pi/2; z=1-ai/r; h=ai*z/(r*(1-ai)); b*=1-pi*(1-z); g*=pi*pi*(1-ai)*h
    return b,b+eps*g/2**len(a)
if __name__=="__main__":
    q=F(1,4)
    print("witness of the paper, x 4/5")
    for e in (0,1):
        print(e,[.8*x for x in run([.25,.25],[1,1],e,60,1500)[:3]],"edge",run([.25,.25],[1,1],e,60,1)[3], "bound",[F(4,5)*x for x in bound([q,q],[F(1),F(1)],e)])
    print("strict witness a=1/4,1/4 b=53/250 eps=9/10 delta=1/100 p=99/100")
    P=F(99,100); d=F(1,100); e=F(9,10); B,G=bound([q,q],[P,P],e)
    I=lambda s,p3:p3*(d+(F(4,5)-d)*s)
    print("I at p", I(B,P),float(I(B,P)),"I sup over all p",I(B,1),float(I(B,1)),"C lower",I(G,P),float(I(G,P)))
    assert I(B,1)<F(53,250)<I(G,P)
    r=run([.25,.25],[.99,.99],.9,60,1500); print("C numeric bracket",[.99*(.01+.79*x) for x in r[:3]],r[3])
    B,G=bound([q,q],[F(9,10)]*2,1); c=F(18,25); print("p=9/10 shared bit delta=0:",c*B,c*G,float(c*B),float(c*G))
    print("m=3 (N=4) unequal p and a")
    a=[.12,.2,.1];p=[.8,.95,.6]
    for e in (0,.9):
        one,lo,hi,ed=run(a,p,e,34,400); print(e,"after one step",one,"bracket",lo,hi,"edge",ed,"bound (5)",bound(a,p,e))

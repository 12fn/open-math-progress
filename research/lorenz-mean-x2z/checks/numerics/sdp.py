"""Exploration SDP: minimise U with U - X^2 Z - LV = sos + W*sos + ... , scaled variables
X=x/sqrt(b q), Y=y/sqrt(b q), Z=z/q, q=r-1.
X'=s(Y-X); Y'=rX-Y-q X Z; Z'=b(XY-Z).  W = Z - b/(2s) X^2 >=0 eventually when b<2s."""
import numpy as np, cvxpy as cp, sys, time
from itertools import product
def mons(n,p=None):
    return [e for e in product(range(n+1),repeat=3) if sum(e)<=n and (p is None or (e[0]+e[1])%2==p)]
def add(*a): return tuple(map(sum,zip(*a)))
def pmul(P,Q):
    R={}
    for a,c in P.items():
        for b,d in Q.items():
            k=add(a,b);R[k]=R.get(k,0)+c*d
    return R
def Lmon(e,s,r,b):
    i,j,k=e;q=r-1;R={}
    def A(m,c):
        if c: R[m]=R.get(m,0)+c
    if i: A((i-1,j+1,k),s*i);A((i,j,k),-s*i)
    if j: A((i+1,j-1,k),r*j);A((i,j,k),-j);A((i+1,j-1,k+1),-q*j)
    if k: A((i+1,j+1,k-1),b*k);A((i,j,k),-b*k)
    return R
def solve(s,r,b,dV,loc=(),obs={(2,0,1):1.},sharp=True,solver="CLARABEL",verbose=False,dS=None):
    """loc: list of polynomials (dicts, even) that are >=0 on the attractor"""
    dS=dS or dV+ (0 if dV%2==0 else 1)
    vm=[e for e in mons(dV,0) if sum(e)]
    rows={}
    def idx(m): return rows.setdefault(m,len(rows))
    import scipy.sparse as sp
    blocks=[];var=[];cons=[]
    def mat(cols):
        I=[];J=[];D=[]
        for j,P in enumerate(cols):
            for m,c in P.items(): I.append(idx(m));J.append(j);D.append(c)
        return I,J,D,len(cols)
    V=cp.Variable(len(vm)); parts=[(mat([Lmon(e,s,r,b) for e in vm]),V)]
    Qs=[]
    for g in [{(0,0,0):1.}]+list(loc):
        dg=max(map(sum,g)); h=(dS-dg)//2
        for p in (0,1):
            B=mons(h,p)
            if not B: continue
            if sharp:
                b0=B[0];C=[{m:1.,b0:-1.} for m in B[1:]]
                # g vanishes at equilibrium? if g(1,1,1)=0 use full basis
                if abs(sum(g.values()))<1e-14: C=[{m:1.} for m in B]
            else: C=[{m:1.} for m in B]
            n=len(C)
            if n==0: continue
            Q=cp.Variable((n,n),PSD=True) if n>1 else cp.Variable((1,1),nonneg=True)
            Qs.append(Q)
            parts.append((mat([pmul(g,pmul(C[i],C[j])) for i in range(n) for j in range(n)]),cp.vec(Q,order="C")))
    for m in obs: idx(m)
    idx((0,0,0))
    N=len(rows)
    U=cp.Variable()
    c=np.zeros(N)
    for m,k in obs.items(): c[rows[m]]-=k
    e0=np.zeros(N);e0[rows[(0,0,0)]]=1
    expr=c+U*e0
    for (I,J,D,n),v in parts:
        expr=expr-sp.csr_matrix((D,(I,J)),shape=(N,n))@v
    pr=cp.Problem(cp.Minimize(U),[expr==0])
    t=time.time()
    try: pr.solve(solver=solver,verbose=verbose,max_threads=1)
    except Exception as ex: return None,str(ex)[:40],0,None
    return U.value,pr.status,time.time()-t,(V.value,[Q.value for Q in Qs])
def Wp(s,r,b): return {(0,0,1):1.,(2,0,0):-b/(2*s)}

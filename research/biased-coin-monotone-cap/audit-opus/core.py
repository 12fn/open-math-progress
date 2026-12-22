"""Independent numerics: covariance of the first n assignments by dynamic programming.
b[k], k=0..S : bias 2p_k-1 at imbalance k (b[0]=0).  Joint moments are computed on the
signed state space, with no use of the sign lemma or of any formula in proof.md."""
import numpy as np
from fractions import Fraction as Fr
def cov(b, n, init=None):
    S=len(b)-1; N=2*S+1; s=np.arange(-S,S+1)
    bs=np.sign(s)*np.asarray(b,float)[np.abs(s)]
    up=(1-bs)/2; dn=(1+bs)/2
    up=up.copy(); dn=dn.copy()
    assert init is not None or S>=n or b[S]==1
    up[-1]=0; dn[0]=0
    mu=np.zeros(N); mu[S]=1
    if init is not None: mu=init.copy()
    A=np.zeros((n,N))                       # A[i,s]=E[T_i 1{D_i=s}]
    for i in range(n):
        u=np.zeros(N); d=np.zeros(N)
        u[1:]=(mu*up)[:-1]; d[:-1]=(mu*dn)[1:]
        A[i]=u-d; mu=u+d
    V=np.zeros((n,N)); v=up-dn              # V[t,s]=E_s T_{t+1}
    for t in range(n):
        V[t]=v
        w=np.zeros(N); w[:-1]+=up[:-1]*v[1:]; w[1:]+=dn[1:]*v[:-1]; v=w
    G=A@V.T
    C=np.eye(n)
    for i in range(n):
        for j in range(i+1,n): C[i,j]=C[j,i]=G[i,j-i-1]
    return C
def lam(C): return np.linalg.eigvalsh(C)[-1]
def covF(b,n):
    """exact rational covariance by brute path-merging, straight from the definition"""
    C=[[Fr(0)]*n for _ in range(n)]
    p=lambda s: Fr(1,2) if s==0 else (1-b(s))/2 if s>0 else (1+b(-s))/2
    for i in range(n):
        st={0:(Fr(1),Fr(0))}
        for j in range(n):
            nx={}; c=Fr(0)
            for s,(m,w) in st.items():
                for e,q in ((1,p(s)),(-1,1-p(s))):
                    if q==0: continue
                    if j==i: a=(m*q,m*q*e)
                    else: a=(m*q,w*q)
                    if j>i: c+=w*q*e
                    o=nx.get(s+e,(Fr(0),Fr(0))); nx[s+e]=(o[0]+a[0],o[1]+a[1])
            if j>i: C[i][j]=C[j][i]=c
            if j==i: C[i][i]=Fr(1)
            st=nx
    return C
def R_of(b, K=None):
    """1+R via formula (2) using float; b list up to level S, geometric/negligible tail assumed"""
    c=[1.0]
    for k in range(1,len(b)):
        c.append(c[-1]*(1-b[k])/(1+b[k]))
        if c[-1]==0: break
    B=len(c)-1; num=0; tail=0
    for k in range(B,0,-1):
        tail=(c[k-1]-c[k])-tail
        num+=tail*tail/c[k-1]
    return num/sum(c[:B])

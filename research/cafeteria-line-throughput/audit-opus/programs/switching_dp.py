# varying permutations: max mean time per block over all block sequences (Karp/Howard on stop states), exact
import itertools,sys
from fractions import Fraction as F
def step(s,k):
    hi=(s>>k)<<k
    if hi: s&=~(hi&-hi); t=0
    else: t=1
    return (s|1<<k)>>1,t
def edges(M):
    n=1<<(M-1);E=[]
    for s0 in range(n):
        # dp over (used,state)->max time
        cur={(0,s0):0}
        for _ in range(M):
            nx={}
            for (u,s),t in cur.items():
                for k in range(M):
                    if not u>>k&1:
                        s2,dt=step(s,k);key=(u|1<<k,s2)
                        if nx.get(key,-1)<t+dt:nx[key]=t+dt
            cur=nx
        for (u,s),t in cur.items():E.append((s0,s,t))
    return n,E
def karp(n,E):
    NEG=-10**9;D=[[NEG]*n for _ in range(n+1)];D[0]=[0]*n
    for k in range(1,n+1):
        a=D[k-1];b=D[k]
        for u,v,w in E:
            if a[u]+w>b[v]:b[v]=a[u]+w
    # start-all variant: use long horizon via super source is valid for Karp with source having 0 edges
    # n vertices + source: D index shifted by one
    best=None
    # one more level
    c=[NEG]*n
    return D
def mcm(n,E):
    # Karp with super source z (edges weight 0 to all): D'_0 only z; D'_{k+1}=D_k on V
    NEG=-10**9;D=[[0]*n]
    for k in range(n):
        a=D[-1];b=[NEG]*n
        for u,v,w in E:
            if a[u]+w>b[v]:b[v]=a[u]+w
        D.append(b)
    # total vertices N=n+1; D'_N = D_n, D'_k=D_{k-1}, k=1..n
    best=F(-1)
    for v in range(n):
        if D[n][v]<0: continue
        m=min(F(D[n][v]-D[k][v],n-k) for k in range(0,n))
        best=max(best,m)
    return best
for M in range(1,9):
    n,E=edges(M); v=mcm(n,E); print(M,"max time per block",v,"bound (2M+1)/3 =",F(2*M+1,3),"min throughput",F(M)/v,"fixed perm",(M+1)//2,flush=True)

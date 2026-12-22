"""(a) brute force over all edge sets with full adjacency eigensolver, against enumerate_graphs.py
(b) closed forms in exact_family.py against the eigensolver (c) inequalities used for n1>=64
(d) gap between H and the best non-isomorphic competitor for sizes with at most 10 vertices"""
import itertools,sys,numpy as np,networkx as nx
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))   # exact_family.py is one level up
from enumerate_graphs import *
import fam,exact_family as xf
from math import sqrt
def full(nb,n0,root=0):
    n1=len(nb);N=n0+n1;A=np.zeros((N,N))
    for j,s in enumerate(nb):
        for i in s:A[i,n0+j]=A[n0+j,i]=1
    w,V=np.linalg.eigh(A);return w[-1],np.abs(V[:,-1])
for n0,n1 in ((2,3),(2,4),(3,3),(3,4),(4,3)):
    E=[(i,n0+j) for i in range(n0) for j in range(n1)];best=[-9.]*6;c=0
    for s in range(1,2**len(E)):
        es=[e for t,e in enumerate(E) if s>>t&1]
        if len(es)<n0+n1-1: continue
        G=nx.Graph();G.add_nodes_from(range(n0+n1));G.add_edges_from(es)
        if not nx.is_connected(G): continue
        c+=1
        A=nx.to_numpy_array(G,nodelist=range(n0+n1));w,V=np.linalg.eigh(A);y=np.abs(V[:,-1])
        for v in range(n0):
            for k,(n,I) in enumerate(((n0+n1,slice(None)),(n0,slice(0,n0)))):
                g=n*y[v]-y[I].sum()
                for l,d in enumerate((1,y.max(),y.sum())): best[3*k+l]=max(best[3*k+l],g/d)
    a,b=min(n0,n1),max(n0,n1);bs,_,_=enumerate_all(a,b);t=0 if n0<=n1 else 1
    assert np.allclose(best,bs[t],atol=1e-9);print("brute",n0,n1,"labelled connected graphs",c,"agrees")
err=0
for n0 in range(2,30):
    for n1 in range(n0+2,40):
        for f,g in ((fam.T2,xf.tree_T),(fam.H,xf.tree_H)):
            nb=f(n0,n1);lam,y=full(nb,n0);N=n0+n1
            v=[N*y[0]-y.sum(),n0*y[0]-y[:n0].sum()];r=[]
            for x in v:r+=[x,x/y.max(),x/y.sum()]
            err=max(err,max(abs(a-float(b[0])) for a,b in zip(r,g(n0,n1))))
print("closed form vs eigensolver, max error",err)
m1=m2=9
for n in range(64,1200):
    for j in range(2,n-1):
        q=n-1-j;k=j+1;D=j*(n-2)-1
        # theorem inequality (I) and (II) with true values
        b=k/D
        for _ in range(60): b=1/(n-3+b-(q-1)/(k+b))
        be=1/n
        for _ in range(60): be=1/(n-1+q*be)
        c=b/(k+b);z=n-1+b;Z=n+q*be;zc=b+(q-1)*c;QQ=b*b+(q-1)*c*c
        assert b<=k/D*(1+1e-12) and c<=1/D and zc<=(n-1)/D and be>=1/n and abs(zc-z*c)<1e-12
        m1=min(m1,(q*be-zc+sqrt(Z)-sqrt(z)-sqrt(z)*c-(n+q)*QQ/2)*sqrt(n))
        if q>=2:m2=min(m2,(q*be-zc-q*QQ/2)*n)
print("n1=64..1199: min sqrt(n1)*slack(I)=",m1," min n1*slack(II)=",m2)
print("gap to runner-up (Euclid, all vertices), at most 10 vertices")
def canon(r,m):
    return min(tuple(sorted(sum(1<<p[i] for i in range(m) if (x+1)>>i&1) for x in r)) for p in itertools.permutations(range(m)))
for N in range(4,11):
    for m in range(2,N//2+1):
        n=N-m;U=subsets(m);acc=[[],[]]
        for rows in comps(n,len(U)):
            rows=rows[canonical(rows,U)];ok,l,a,b=evaluate(rows,U);rows=rows[ok]
            for t,(r,o) in enumerate(((a,b),(b,a))):
                s=scores(r,o)[:,0];acc[t]+=[(x,tuple(y)) for x,y in zip(s,rows) if x>s.max()-.4]
        for t in ((0,1) if m<n else (0,)):
            L=sorted(acc[t],reverse=True);top=L[0];ct=canon(top[1],m);hc=canon(Hrows(m,n,bool(t))[0],m)
            run=next((x for x in L if canon(x[1],m)!=ct),None)
            print((m,n) if t==0 else (n,m),"max",round(top[0],8),"is H" if ct==hc else "NOT H","gap",None if run is None else round(top[0]-run[0],6))

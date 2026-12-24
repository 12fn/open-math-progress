# Quartet amplification: (a) exact lemma on small random trees with the full M; (b) the real p=3 reduction.
import random, itertools
from math import comb
import numpy as np, sys
from trees_check import *
random.seed(77)
def joined(X,Y):
    """edge between the two roots, forget directions; X root id returned"""
    ax,lx,rx,_=graph(X);ay,ly,ry,_=graph(Y);n=len(ax)
    adj=[list(v) for v in ax]+[[w+n for w in v] for v in ay]
    adj[rx].append(ry+n);adj[ry+n].append(rx);lf=dict(lx);lf.update({k:v+n for k,v in ly.items()})
    return adj,lf,rx
# (a) A random binary, B with one unresolved vertex at the root, both of N leaves, M=C(N,4)+1
bad=0;cnt=0
for N,k in [(5,3),(5,4),(5,5),(6,3),(6,4),(6,5),(6,6)]:
    for rep in range(6 if k<6 else 2):
        M=comb(N,4)+1;old=[('o',i) for i in range(N)];new=[('n',i) for i in range(M)];order=old+new
        A=rand_binary([leaf(x) for x in old]);sh=old[:];random.shuffle(sh)
        parts=[[x] for x in sh[:k]]
        for x in sh[k:]: random.choice(parts).append(x)
        gs=[rand_binary([leaf(x) for x in P]) for P in parts];B=('N',)+tuple(gs)
        W=rand_binary([leaf(x) for x in new])
        T=triples(N);ta=ttop(A,old,T);dT=[int((ta!=ttop(R,old,T)).sum()) for R in rooted_all(gs)]
        Q=quads(N+M);aA,lA,_=joined(A,W);qa=qtop(aA,lA,order,Q);assert (qa<3).all() and max(map(len,aA))==3
        aB,lB,rb=joined(B,W);assert len(aB[rb])==k+1
        dQ=[]
        for R in refine_vertex(aB,rb):
            q=qtop(R,lB,order,Q);assert (q<3).all();dQ.append(int((qa!=q).sum()))
        cnt+=1
        ok=len(dQ)==len(dT) and sorted(x//M for x in dQ)==sorted(dT) and max(dQ)//M==max(dT) and min(dQ)//M==min(dT)
        for t in range(0,max(dT)+3): ok&=(max(dQ)>=M*t)==(max(dT)>=t)
        bad+=not ok
print('(a) small instances with full M:',cnt,'failures',bad,flush=True)
# (b) p=3 reduction, 96 old leaves + 5 new ones, all quartets, all 15 unrooted refinements
order0=[(i,x) for i in range(24) for x in range(4)];T=triples(96);m1=5;M=comb(96,4)+1
new=[('n',i) for i in range(m1)];order=order0+new;Q=quads(96+m1)
allold=Q[3]<96;bad=0
for arcs in [[(0,1),(1,2),(2,0)],[(0,1),(1,0),(1,2)],[(0,1),(1,0),(1,2),(2,1),(0,2),(2,0)],[(0,1),(0,2),(1,2)],[(0,1),(1,2),(2,0),(0,2)]]:
    A0,A,g,L,z,labs=construct(3,arcs);b=fas(3,arcs)
    a0=ttop(A0,order0,T);r0=ttop(rooted_all(g)[0],order0,T);C=int((a0!=r0).sum())
    a=ttop(A,order0,T);dT=sorted(int((a!=ttop(R,order0,T)).sum()) for R in rooted_all(g))
    W=rand_binary([leaf(x) for x in new]);aA,lA,_=joined(A,W);qa=qtop(aA,lA,order,Q)
    aB,lB,rb=joined(('N',)+tuple(g),W);full=[];coef=[]
    for R in refine_vertex(aB,rb):
        dif=qa!=qtop(R,lB,order,Q);tot=int(dif.sum());e=int(dif[allold].sum())
        assert (tot-e)%m1==0;coef.append((tot-e)//m1);full.append(M*((tot-e)//m1)+e)   # exact linearity in the number of new leaves
    ok=sorted(coef)==dT and len(coef)==15
    for k in range(len(arcs)+1): ok&=(max(full)>=M*(C+len(arcs)-2*k))==(b<=k)
    bad+=not ok
    print('   arcs',arcs,'fas',b,'max d_T-C',max(dT)-C,'ok',ok,flush=True)
print('(b) failures',bad)

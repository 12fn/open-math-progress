"""Floating-point scan: are optimal placements at one fixed P_D (or one fixed P_F) always comparable?
Control line: number of incomparable pairs of optima when neither value is fixed.  numpy.  usage: fixed_line_scan.py Mmin Mmax grid"""
import sys; 
import numpy as np
from math import comb
from itertools import product
from fractions import Fraction as Q
from check_all_M import partitions,correct,incomparable
G=int(sys.argv[3])
for M in range(int(sys.argv[1]),int(sys.argv[2])+1):
    P=list(partitions(M,M)); ii,jj=np.triu_indices(G+1,1); k=ii>0; ii,jj=ii[k],jj[k]; f=ii/G; d=jj/G
    Fp=np.array([f**a*(1-f)**(M-a) for a in range(M+1)])
    x=d/f; z=(1-d)/(1-f)
    from collections import Counter
    V=[]
    for v in P:
        # multisets of alarm counts for equal sites
        cnt=Counter(); base=[()] 
        groups=[(s,v.count(s)) for s in sorted(set(v))]
        def ms(s,c,top):
            if c==0: yield (),1; return
            for a in range(top,-1,-1):
                for r,w in ms(s,c-1,a): yield (a,)+r,w
        opts=[]
        for s,c in groups:
            o=[]
            for t,_ in ms(s,c,s):
                w=1; left=c
                for a in set(t): q=t.count(a); w*=comb(left,q)*comb(s,a)**q; left-=q
                o.append(({(s,a) for a in t},sum(t),w))
            opts.append(o)
        tot=np.zeros(len(f)); lr={}
        for c in product(*opts):
            A=sum(o[1] for o in c); w=1; K=set()
            for o in c: w*=o[2]; K|=o[0]
            m=np.ones(len(f))
            for s,a in K:
                if (s,a) not in lr: lr[s,a]=x**a*z**(s-a)
                m=np.maximum(m,lr[s,a])
            tot+=w*Fp[A]*m
        V.append(tot)
    V=np.array(V); o=np.sort(V,0); arg=V.argmax(0); lead=o[-1]-o[-2]
    W=sorted({int(a) for a in arg[lead>1e-10]}); c=[(P[a],P[b]) for i,a in enumerate(W) for b in W[:i] if incomparable(P[a],P[b])]
    print("M",M,"control:",len(W),"optima,",len(c),"incomparable pairs over the whole triangle")
    for name,key,other in (("PD",jj,ii),("PF",ii,jj)):
        best=None; vals=set()
        for q in range(1,G+1):
            idx=np.where((key==q)&(lead>1e-10))[0]; opt={}
            for i in idx:
                if arg[i] not in opt or lead[i]>lead[opt[arg[i]]]: opt[arg[i]]=i
            for a in opt:
                for b in opt:
                    if a<b and incomparable(P[a],P[b]):
                        vals.add(q); m=min(lead[opt[a]],lead[opt[b]])
                        if best is None or m>best[0]: best=(m,q,P[a],int(other[opt[a]]),P[b],int(other[opt[b]]))
        print("M",M,"fixed",name,"incomparable for",len(vals),"grid values",(min(vals)/G,max(vals)/G) if vals else "",best,flush=True)

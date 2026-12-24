# p=5: 120 entries, 720 leaves, 61,949,040 triples; all 945 refinements; exact count by label classes read off the real trees.

import numpy as np, sys
from trees_check import *
random.seed(5);bad=0
p=5;L=120;order=[(i,x) for x in range(p+1) for i in range(L)]
labtr=list(itertools.combinations(range(p+1),3))
def classcounts(H):
    out={}
    for x,y,w in labtr:
        X=slice(x*L,x*L+L);Y=slice(y*L,y*L+L);W=slice(w*L,w*L+L)
        a=H[X,Y][:,:,None];b=H[X,W][:,None,:];c=H[Y,W][None,:,:]
        out[x,y,w]=(int((a>b).sum()),int((b>a).sum()),int(np.broadcast_to((c>a)&(c>b),(L,L,L)).sum()))
        assert sum(out[x,y,w])==L**3
    return out
def rtop(R):   # topology of label triples in R (0: xy|w, 1: xw|y, 2: yw|x)
    t=ttop(R,list(range(p+1)),triples(p+1));return t
Rs=[rtop(R) for R in rooted_all([leaf(x) for x in range(p+1)])];assert len(Rs)==945
tests=[]
for n,m in [(3,3),(4,6),(4,8),(4,12),(5,5),(5,8),(5,10),(5,13),(5,16),(5,20)]:
    aa=[(u,v) for u in range(n) for v in range(n) if u!=v];tests.append((n,random.sample(aa,m)))
for n,arcs in tests:
    A0,A,g,_,z,labs=construct(p,arcs)
    c0=classcounts(lcadepth(A0,order));c1=classcounts(lcadepth(A,order))
    ok=all(v==(L**3//3,)*3 for v in c0.values())
    N3=len(labtr)*L**3
    d=[N3-sum(c1[t][r[i]] for i,t in enumerate(labtr)) for r in Rs]
    base=N3-len(labtr)*L**3//3
    b=fas(n,arcs);ok&= max(d)-base==len(arcs)-2*b and min(d)-base==-(len(arcs)-2*fas(n,[(v,u) for u,v in arcs]))
    bad+=not ok;print('  n',n,'m',len(arcs),'fas',b,'max shift',max(d)-base,'ok',ok,flush=True)
print('p=5 failures',bad)

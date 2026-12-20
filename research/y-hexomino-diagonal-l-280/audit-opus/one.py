import sys, time
sys.path.insert(0,'.')
from yaudit import *
from pysat.solvers import Cadical153
kind,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
t0=time.time()
if kind=='tip':
    w,r=a,b; cells={(x,y) for x in range(w) for y in range(r+4)}; must={c for c in cells if c[1]<r}
else:
    w,W=a,b; cells=Lcells(W,w); must=None
cnf,P=build(cells,must)
if cnf is None: print(kind,a,b,'UNSAT-trivial',0,len(P)); sys.exit()
s=Cadical153(bootstrap_with=cnf.clauses); res=s.solve()
if res:
    m=set(l for l in s.get_model() if l>0); ch=[P[i-1] for i in m if i<=len(P)]
    cov=[c for pl in ch for c in pl]; ok=len(cov)==len(set(cov)) and set(cov)>=(must or cells)
    out='SAT'+('' if ok else '-BADMODEL')
else: out='UNSAT'
print(kind,a,b,out,round(time.time()-t0,1),len(P),flush=True)

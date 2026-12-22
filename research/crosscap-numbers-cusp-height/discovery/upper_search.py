from explore import *
import highspy,regina as R,os
from pathlib import Path
def compact(pd,seed):
 R.RandomEngine.reseedWithDefault()
 for _ in range(seed):R.RandomEngine.rand(128)
 T=R.Link.fromPD(pd).complement()
 T.idealToFinite();T.intelligentSimplify()
 return T,T.meridian().index()
def solve(T,mer,b,M):
 h=highspy.Highs()
 for key,val in dict(threads=1,output_flag=False,time_limit=8.).items():h.setOptionValue(key,val)
 N=T.size()
 W=h.addVariables(T.countEdges(),type=highspy.HighsVarType.kInteger,ub=4*M)
 h.addConstr(W[mer]==1)
 x=h.addVariables(7*N,type=highspy.HighsVarType.kInteger,ub=M)
 y=h.addBinaries(3*N)
 for i,t in enumerate(T.tetrahedra()):
  h.addConstr(sum(y[3*i+j] for j in range(3))<=1)
  for j in range(3):h.addConstr(x[7*i+4+j]<=M*y[3*i+j])
  for a in range(4):
   for d in range(a):
    h.addConstr(W[t.edge(a,d).index()]==x[7*i+a]+x[7*i+d]+sum(x[7*i+3+j] for j in range(1,4) if j!=a^d))
 h.addConstr(sum((2-int(e.isBoundary()))*W[e.index()] for e in T.edges())-sum((1+int(k%7>=4))*x[k] for k in range(7*N))==2-2*b)
 h.minimize(sum(W))
 print('milp',T.size(),h.modelStatusToString(h.getModelStatus()),h.getRunTime(),flush=True)
 if not h.getSolution().value_valid:return
 v=[round(h.val(x[i])) for i in range(7*N)]
 S=R.NormalSurface(T,R.NS_STANDARD,v)
 print(S.eulerChar(),S.isOrientable(),S.isConnected(),S.countBoundaries(),flush=True)
 if S.isConnected() and not S.isOrientable() and S.countBoundaries()==1:return v
for name in knots:
 path=Path('upper',name+'.json');path.parent.mkdir(exist_ok=True)
 if path.exists():continue
 pd=json.loads(rows[name]['pd_notation']);b=3 if name.endswith('113') else 4
 size,m=min(best(pd))
 d=dict(pd=pd)
 if size==b:d['mask']=m
 else:
  for seed in range(20):
   print(name,seed,flush=True)
   T,mer=compact(pd,seed)
   v=solve(T,mer,b,[4,8,5,12][seed%4])
   if v:
    d.update(seed=seed,mer=mer,sig=T.isoSig(),coords=v);break
  else:continue
 path.write_text(json.dumps(d)+'\n')

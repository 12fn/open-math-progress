import functools;print=functools.partial(print,flush=True)
from ref import *
import math
ex=ThreadPoolExecutor(12); F=lambda x:float(x)
def pm(f,L): return list(ex.map(f,L))
print('C4: 2021 form, |v(0)|=(R0-1)^2, one-node seed and parallel; |v-vapx|/(R0-1)^2')
for n in ('P3w','T4'):
  B,d=NET[n]
  for kind in ('par','node1'):
    def g(e):
      B1,d1,e1,x,w,v=setup(B,d,e); a=mp.sqrt(sum(t*t for t in v))
      if kind=='par': r=run(B,d,e,1,mp.log(e1**2/a))
      else: r=run(B,d,e,[1]+[0]*(len(d)-1),mp.log(e1**2/v[0]))
      return r['supE']*F(a)/float(e)**2
    print(' ',n,kind,['%.4f'%x for x in pm(g,['1e-1','1e-2','1e-3','1e-4','1e-5'])])

import functools;print=functools.partial(print,flush=True)
from ref import *
import math
ex=ThreadPoolExecutor(12); F=lambda x:float(x)
def pm(f,L): return list(ex.map(f,L))
print('A2: limit approached with S=S*+sqrt(eps)D (P3w, D=(1,-1,.5)); general seed')
B,d=NET['P3w']; D=['1','-1','0.5']; sd=['0.7','0.1','0.5']
def dd(e): return [mp.mpf(a)+mp.sqrt(mp.mpf(e))*mp.mpf(b)/4 for a,b in zip(d,D)]
es=['1e-2','1e-3','1e-4','1e-5']
print('  I =',[round(r['I'],6) for r in pm(lambda e:run(B,dd(e),e,sd),es)],'lim',F(limit(B,d,sd)['lim']))
print('C1: sup E/eps for parallel seeds c0=.3,eps,eps^2,eps^4,eps^6; slope per log(1/c0); and I')
for n in ('P3w','T4','C5d','P3e','C5'):
  B,d=NET[n]; L=limit(B,d,None); pred=F(L['s']*L['Kf']/4)
  for e in ('1e-2','1e-3','1e-4'):
    le=math.log(float(e)); lc=[math.log(.3),le,2*le,4*le,6*le]
    R=pm(lambda l:run(B,d,e,1,l),lc); s=[r['supE']/float(e) for r in R]
    print(' ',n,e,'sup/eps',['%.4f'%x for x in s],'slope %.5f pred s*Kf/4 %.5f'%((s[4]-s[3])/(-2*le),pred),'I',['%.4f'%r['I'] for r in R],
      '| lam_max version sup/eps',['%.4f'%(r['supAlt']/float(e)) for r in R],'(lam-w)/eps^2 %.6f f.Gf %.6f'%(F((R[0]['lam']-R[0]['w'])/mp.mpf(e)**2),F(L['Kf']*L['s']**2)))
print('C2: c0=exp(-L/eps): sup|c-q| vs tanh(s Kf L/4)')
for n in ('P3w','T4','P3e'):
  B,d=NET[n]; L=limit(B,d,None); k=F(L['s']*L['Kf'])
  J=[(e,l) for e in ('1e-2','3e-3','1e-3') for l in (1,3,10,30,100) if l/float(e)<10500]
  for (e,l),r in zip(J,pm(lambda j:run(B,d,j[0],1,-j[1]/float(j[0])),J)): print(' ',n,e,l,'supE %.5f supC %.5f pred %.5f  lam_max version sup/eps %.3f'%(r['supE'],r['supC'],math.tanh(k*l/4),r['supAlt']/float(e)))
print('C3: c0=exp(-1/eps^2)')
for n in ('P3w','T4'):
  B,d=NET[n]
  for e in ('0.05','0.02','0.01'): r=run(B,d,e,1,-1/float(e)**2); print(' ',n,e,'supE %.6f'%r['supE'])
print('C4: 2021 form, |v(0)|=(R0-1)^2, one-node seed and parallel; |v-vapx|/(R0-1)^2')
for n in ('P3w','T4','C5','P3e'):
  B,d=NET[n]
  for kind in ('par','node1'):
    def g(e):
      B1,d1,e1,x,w,v=setup(B,d,e); a=mp.sqrt(sum(t*t for t in v))
      if kind=='par': r=run(B,d,e,1,mp.log(e1**2/a))
      else: r=run(B,d,e,[1]+[0]*(len(d)-1),mp.log(e1**2/v[0]))
      return r['supE']*F(a)/float(e)**2
    print(' ',n,kind,['%.4f'%x for x in pm(g,['1e-1','1e-2','1e-3','1e-4','1e-5','1e-6'])])

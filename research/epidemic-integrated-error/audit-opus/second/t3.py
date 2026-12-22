import functools;print=functools.partial(print,flush=True)
from ref import *
import math
ex=ThreadPoolExecutor(12); F=lambda x:float(x)
def pm(f,L): return list(ex.map(f,L))
print('B: homogeneous limit, cures equal only in the limit: P3e / C5 with S=I+delta*D, c0->0')
for n,D in (('C5',['0','0.4','-0.2','0.1','-0.3']),):
  B,d=NET[n]
  for e in ('1e-2','1e-3','1e-4'):
    le=math.log(float(e))
    for dl,nm in ((1/abs(le)**.5,'log^-1/2'),(1/abs(le),'log^-1'),(abs(le)**-0.25,'log^-1/4')):
      dd=[1+mp.mpf(dl)*mp.mpf(x) for x in D]
      R=pm(lambda l:run(B,dd,e,1,l),[math.log(.3),2*le,-abs(le)**3, -abs(le)**4]); print(' ',n,e,'delta',nm,'%.3f'%dl,'I for c0=.3,eps^2,e^-log^3,e^-log^4',['%.4f'%r['I'] for r in R])
  for e in ('1e-2','1e-3'):
    print('   exact equal cures',n,e,['%.3g'%r['I'] for r in pm(lambda l:run(B,d,e,1,l),[-1,-50,-1000])])
print('D(i): (1/T)*I and D(ii) int E^2, parallel seeds')
for n in ('P3w','T4'):
  B,d=NET[n];L=limit(B,d,None)
  for nm,fn in (('c0=.3',lambda e:math.log(.3)),('c0=eps^2',lambda e:2*math.log(e)),('log1/c0=eps^-.25',lambda e:-e**-.25),('log1/c0=eps^-.5',lambda e:-e**-.5),('log1/c0=eps^-.75',lambda e:-e**-.75)):
    R=pm(lambda e:run(B,d,e,1,fn(float(e))),['1e-2','1e-3','1e-4'])
    out=[]
    for r in R:
      e=F(r['eps']);T=(math.log(99)-F(mp.log(r['c0'])))/F(r['w']); out.append('avg %.2e I2 %.4f I %.3f'%(r['I']/T,r['I2'],r['I']))
    print(' ',n,nm,out)
print('T4hom: Theorem 4 as printed, v_hom(0)=v(0): sup|v-v_hom|/|v_inf|/eps, seeds c0=.3,eps,eps^2,eps^6; then plain vs seeds of node 1 only')
def hom(n,e,l,kind='par'):
    B0,d0=NET[n]; B,d,ep,x,w,v=setup(B0,d0,e); m=len(d)
    S1=sum(x);S3=sum(t**3 for t in x);mn=min(x);dh=sum(d[i]*x[i]**3 for i in range(m))/S3
    gam=ep*sum(d[i]*x[i]**2 for i in range(m))/sum(d[i]*x[i]**3 for i in range(m))
    bh=dh/S1*(1+gam*S3)*mn
    BB=mp.matrix(2*m,2*m)
    for i in range(m):
        for j in range(m): BB[i,j]=B[i,j]; BB[m+i,m+j]=bh
        BB[m+i,m+i]=bh*(1/mn-1/x[i])*S1+bh
    # check: steady state of hom system is gamma*x1
    chk=max(abs(-dh*gam*x[i]+(1-gam*x[i])*sum(BB[m+i,m+j]*gam*x[j] for j in range(m))) for i in range(m)); assert chk<mp.mpf(10)**-30
    c=mp.exp(mp.mpf(l)); v0=[c*t for t in v] if kind=='par' else [c*v[0]]+[mp.mpf(0)]*(m-1)
    r=call(2*m,1,BB,list(d)+[dh]*m,list(v),v0+v0,w,w,45-l+5); return r['supE']/float(e)
for n in ('P3w','T4','P3e'):
  for e in ('1e-2','1e-3','1e-4'):
    le=math.log(float(e)); print(' ',n,e,['%.4f'%z for z in pm(lambda l:hom(n,e,l),[math.log(.3),le,2*le,6*le])])

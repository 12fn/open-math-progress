import functools;print=functools.partial(print,flush=True)
from ref import *
import math
ex=ThreadPoolExecutor(12); F=lambda x:float(x)
def pm(f,L): return list(ex.map(f,L))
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
    assert abs(top(BB[m:2*m,m:2*m],[dh]*m)[0]-1-gam*S3)<mp.mpf(10)**-30
    c=mp.exp(mp.mpf(l)); v0=[c*t for t in v] if kind=='par' else [c*v[0]]+[mp.mpf(0)]*(m-1)
    r=call(2*m,1,BB,list(d)+[dh]*m,list(v),v0+v0,w,w,45-l+5); return r['supE']/float(e)
for n in ('P3w','T4','P3e'):
  for e in ('1e-2','1e-3','1e-4'):
    le=math.log(float(e)); print(' ',n,e,['%.4f'%z for z in pm(lambda l:hom(n,e,l),[math.log(.3),le,2*le,6*le])])

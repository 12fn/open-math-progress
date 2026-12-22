from ref import *
import time
seeds={'P3w':['0.7','0.1','0.5'],'T4':['0.9','0.2','0.4','0.05'],'C5':['0.9','0.1','0.3','0.6','0.2'],'C5d':['0.1','0.8','0.3','0.6','0.2'],'P3e':['0.05','0.6','0.9']}
jobs=[(n,k,e) for n in NET for k in ('gen','par') for e in ('1e-1','1e-2','1e-3','1e-4')]
def go(j):
    n,k,e=j; B,d=NET[n]; return j,run(B,d,e,seeds[n] if k=='gen' else '0.3')
with ThreadPoolExecutor(12) as ex: R=dict(ex.map(go,jobs))
for n in NET:
  for k in ('gen','par'):
    L=limit(*NET[n],seeds[n] if k=='gen' else '0.3')
    v=[R[n,k,e]['I'] for e in ('1e-1','1e-2','1e-3','1e-4')]
    print(n,k,' '.join('%.8f'%x for x in v),'| lim %.8f = %.6f + %.6f'%(L['lim'],L['fast'],L['slow']),'richardson %.9f'%((10*v[3]-v[2])/9),'Kf %.5f Kg %.5f kappa %.5f'%(L['Kf'],L['Kg'],L['kappa']),'res',R[n,k,'1e-4']['res'])

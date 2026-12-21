import json, numpy as np, rm_lib as R, search2 as S, sys
from scipy.integrate import solve_ivp
new=set(sys.argv[1].split(','))
for l in open('all.jsonl'):
    r=json.loads(l)
    if r['net'] not in new: continue
    net=tuple(r['net'][i:i+2] for i in range(0,8,2))
    for k in r['maybe_rates']:
        res=S.analyze(net,1,R.FixedRng(k))
        f=R.rhs(net,np.array(k))
        z0=1e-3*np.array([0.7,0.7])
        s=solve_ivp(f,(0,1e12),z0,method='LSODA',rtol=1e-10,atol=1e-22,t_eval=[1e4,1e6,1e8,1e10,1e12])
        print(r['net'],['%.3g'%x for x in k],res['maybe_kinds'] if res['maybe'] else res.get('hit_kinds'),[('%.2e,%.2e'%tuple(s.y[:,j])) for j in range(s.y.shape[1])])

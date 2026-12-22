# all 800 author rows: local+random attack around and away from author's optimum with my cost function
import csv,numpy as np,opt
from scipy.optimize import minimize
rng=np.random.default_rng(3); low=9;hi=0
for r in csv.DictReader(open('../map.csv')):
    a,b=float(r['a']),float(r['b']); e=np.hypot(a,b); al=2*np.arctan2(a,b); F=float(r['found'])
    N=60000; sc=10**rng.uniform(-3,0,N)
    t1=np.where(rng.random(N)<.5,rng.uniform(-np.pi,np.pi,N),np.pi+sc*rng.normal(size=N)); t2=np.where(rng.random(N)<.6,rng.uniform(-np.pi,np.pi,N),-t1+sc*.1*rng.normal(size=N))
    h=np.where(rng.random(N)<.15,-1,1)*np.exp(np.abs(rng.normal(0,1.2,N))*10**rng.uniform(-4,0,N)*rng.choice([-1,1,1],N))
    C=opt.cost((t1,t2,h),e,al); idx=np.argsort(C)[:400]; pick=[]
    for i in idx:
        if all(abs(t1[i]-t1[j])+abs(t2[i]-t2[j])>.1 for j in pick): pick.append(i)
        if len(pick)==4: break
    best=9
    for i in pick:
        p=np.array([t1[i],t2[i],h[i]])
        for st in(.02,.003):
            s=minimize(lambda z:float(opt.cost(z,e,al)),p,method='Nelder-Mead',options=dict(xatol=1e-11,fatol=1e-15,maxiter=1500,initial_simplex=p+np.vstack([np.zeros(3),np.diag([st,st,st*min(1,5*a)])]))); p=s.x
        best=min(best,s.fun)
    q=best/F
    if q<low: low=q; print("new lowest",r['e'],r['deg'],q,flush=True)
    hi+=q<1+1e-5
print("rows matched to 1e-5:",hi,"of 800; lowest mine/author",low)

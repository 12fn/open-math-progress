import numpy as np,opt,csv
from scipy.optimize import differential_evolution as DE
M={(r['e'],r['deg']):r for r in csv.DictReader(open('../map.csv'))}
low=9
for es in('0.5','0.724','0.9','0.95','0.98','0.99'):
    for ad in('1','20','60','100','140','170','180'):
        e=float(es); al=np.radians(float(ad)); r=[]
        for sg in(1,-1):
            r.append(min(DE(lambda z:float(opt.cost((z[0],z[1],sg*np.exp(z[2])),e,al)),[(0,2*np.pi),(-np.pi,np.pi),(-1,3.5)],popsize=30,maxiter=500,tol=1e-12,atol=1e-14,seed=s,polish=False).fun for s in(1,2)))
        F=float(M[es,ad]['found']); low=min(low,min(r)/F)
        print(es,ad,f"author found {F:.7f} DE prograde {r[0]:.7f} retrograde {r[1]:.7f}",flush=True)
print("min DE/author found",low)

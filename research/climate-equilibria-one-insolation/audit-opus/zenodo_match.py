"""Polish rows of the authors' deposited eps=0 symmetric profiles with hp.py at the same Q; report the differences."""
import sys,os
import numpy as np
from hp import *
from multiprocessing import Pool
d=sys.argv[1]; n=315
def job(a):
    f,q,Te,Tp,th=a
    try:
        r=match(Te,Tp,mpf(repr(q)))
        prof=[]
        P=r[2][3]+r[3][3]
        for t in th:
            tt=mpf(min(t[0],float(pi)-t[0])); 
            for t0,h,c,_ in P:
                if min(t0,t0+h)<=tt<=max(t0,t0+h): prof.append(abs(float(ev(c,tt-t0)[0])-t[1])); break
        return f,q,float(r[0]),float(r[1]),2*(len(r[2][2])+len(r[3][2])),max(prof),(float(r[4]) if signs(r[2],r[3]) else 'BADSIGN')
    except Exception as e: return f,q,str(e)
jobs=[]
for f in sorted(os.listdir(d)):
    if not f.endswith('.txt') or 'asym' in f: continue
    v=np.array([float(s.strip().replace('*^','e')) for s in open(os.path.join(d,f)) if s.strip()]).reshape(-1,n+1)
    for i in sorted({0,len(v)//2,len(v)-1}):
        g=np.arange(0,np.pi,.01); T=v[i,1:]
        jobs.append((f[:-4],float(v[i,0]),float(np.interp(np.pi/2,g,T)),float(T[0]),[(g[k],T[k]) for k in range(0,n,7)]))
with Pool(4) as p:
    for r in p.imap(job,jobs):
        print(r[0].ljust(50),r[1],*( [f'T_eq {r[2]:.5f} T_pole {r[3]:.5f} crossings {r[4]} max|diff to authors| {r[5]:.1e} residual {r[6]}'] if len(r)>3 else r[2:]),flush=True)

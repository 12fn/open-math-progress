"""Independent benchmark for indep_total_known.py: same lattice law, raw values, total NOT known, any maximiser wins."""
import numpy as np
for beta,scale,ns in ((1.0,4,(10,20,40)),(1.5,10,(10,20,40,60)),(3,24,(10,20,40,80)),(6,40,(10,20,40,80))):
    N=2_000_000;u=np.arange(N+1.);sv=lambda k:np.where(k<=scale,1.,(np.maximum(k,1)/scale)**-beta)
    f=sv(u)-sv(u+1);f[0]=0;F=np.cumsum(f)
    A=np.ones(N+1);C=np.zeros(N+1)
    for m in range(1,max(ns)+1):
        g=f*np.maximum(A,C);S=np.cumsum(g[::-1])[::-1]
        if m in ns: print(beta,scale,m,"raw value %.5f"%g.sum())
        # continue from max x: draw u<x keep x; u=x: equal max counts as record; u>x new
        C=(F-f)*C+S; A=F*A

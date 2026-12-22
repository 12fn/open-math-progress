"""Numerical: width of the bistable window (fold of cycles) at the Table 1 rates for several (q,k)."""
from n4_branchA import *; from scipy.optimize import brentq
import sys
for q,k in [(80,100),(150,300),(200,200),(200,300),(300,300),(300,1000),(500,1000),(1000,1000),(1000,3000),(3000,1e4)]:
    p0=brentq(lambda f:crit(T1,steady(T1,q,k,f)),.055,.0635,xtol=1e-15); fam=fT(q,k)
    st={'m':0,'U':None}
    def cb(U,M):
        d=U[-1]/p0-1
        if d<st['m']: st['m']=d; st['U']=(U.copy(),M)
        return d>0 and st['m']<0
    continuation(fam,p0,steps=40,cb=cb,ds=.01,dsmax=.1); 
    if st['U'] is None: print(q,k,'no fold'); continue
    U,M=st['U']; Y=U[:6*M].reshape(M,6); t0=fam.tot(p0);t1=fam.tot(U[-1]); print('q=%g k=%g f*=%.7f fold %.3e  x5 at fold [%.4g,%.4g] x5*=%.4g  totals Hopf %s dtot at fold %s'%(q,k,p0,st['m'],Y[:,3].min(),Y[:,3].max(),fam.f(p0)[1][4],np.round(t0,4),t1-t0),flush=True)

"""Test of the certificates in floating point, from the definition (chain, exponentials and exit counts from two_bonds_check.py, not from storage_certificates.py).
(1) d/dt V + a_0 e_0 x <= J + sum_K c_b (a_b - r_b) at random laws and rates, with central differences of V along the flow. (2) No gain for random schedules with strong pulses."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import numpy as np,json,glob,os
from fractions import Fraction as F
from scipy.linalg import expm
from two_bonds_check import chain,current
rng=np.random.default_rng(11);files=0
for fn in sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates','*.json'))):
    Z=json.load(open(fn));L=len(Z['capacities']);r=np.array([float(F(t)) for t in Z['rates']]);c=np.array([float(F(t)) for t in Z['c']]);J=float(F(Z['J']));K=Z['varying'];n=1<<L;U=chain(L)
    # certificate states: tuples in lexicographic order, site 1 most significant
    perm=[sum(((i>>(L-j))&1)<<(j-1) for j in range(1,L+1)) for i in range(n)]
    ks=np.array([[int(t) for t in u.split(',')] for u in Z['V']]);cf=np.array([float(F(v)) for v in Z['V'].values()]);V=lambda x:float(cf@np.prod(x[perm][ks],1))
    slack=[]
    for _ in range(300):
        x=rng.dirichlet(np.full(n,rng.choice([.1,1.])));a=r.copy()
        for b in K:a[b]=np.exp(rng.normal(0,2))*rng.integers(0,2)
        M=np.tensordot(a,U[:,:n,:n],1);h=1e-4/(1+a.max());dV=(V(expm(M*h)@x)-V(x+0) - (V(expm(-M*h)@x)-V(x+0)))/2/h
        cur=a[0]*sum(x[s] for s in range(n) if not s&1);slack.append((J+c[K]@(a[K]-r[K])-dV-cur)/(1+a.max()))
    gap=[]
    for _ in range(150):
        N=rng.integers(2,7);ph=[]
        for _ in range(N):
            a=r.copy()
            for b in K:a[b]=np.exp(rng.normal(-1,2.2))
            ph.append((a,np.exp(rng.normal(-1,1.2))))
        T=sum(t for _,t in ph);mean=sum(a*t for a,t in ph)/T;f=r[K].mean()/mean[K].mean() if len(K)==1 else 1
        if len(K)==1: # rescale so that the mean is exactly r_b
            ph=[(np.where(np.isin(np.arange(L+1),K),a*f,a),t) for a,t in ph]
        else: # equal means
            ph=[(a*r/mean,t) for a,t in ph]
        gap.append(1-current(U,ph)/J)
    print(os.path.basename(fn)[:-5],'least slack %.2e'%min(slack),'loss of 150 random schedules with the same means: min %.2e max %.2e'%(min(gap),max(gap)),flush=True);assert min(slack)>-1e-6 and min(gap)>-1e-10,'a certificate fails in floating point';files+=1
assert files==13,'number of certificates'
print('CHECK PASSED')

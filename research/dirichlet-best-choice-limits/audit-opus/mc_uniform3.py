# brute-force n=3 uniforms: optimal by conditional binning on r after draw 1, exact rule after draw 2 (last item known)
import numpy as np
g=np.random.default_rng(1);N=20_000_000
X=g.random((N,3));b=X.argmax(1);r=(X[:,1]+X[:,2])/X[:,0]
win_stop=b==0
win_go=b!=0       # after passing 1, player knows D3=1-D1-D2 so picks the larger of 2,3
bins=np.quantile(r,np.linspace(0,1,2001)[1:-1]);k=np.digitize(r,bins)
print(np.maximum(np.bincount(k,win_stop),np.bincount(k,win_go)).sum()/N)

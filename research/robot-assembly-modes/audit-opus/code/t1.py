from hc import *
import time
for n in range(3,9):
    rng=np.random.default_rng(100+n);t0=time.time()
    c=lambda:rng.normal()+1j*rng.normal()
    C=[(c(),c()) for _ in range(n)];r=[c() for _ in range(n)];t=[c() for _ in range(n)]
    R=solve(n,cyc(n),C,r,t,seed=n)
    print('generic',n,{k:R[k] for k in('paths','finished','torus','distinct','rest')},'pred',2**(n+1)-4,'res',verify(R['sols'],cyc(n),C,r,t),'s vals',nsep(R['sols'],C,r),round(time.time()-t0,1),flush=True)
for n in range(3,9):
    w=np.exp(2j*np.pi/n);C=[(w**i,w**-i) for i in range(n)];r=[1.37]*n;t=[0.83]*n
    R=solve(n,cyc(n),C,r,t,seed=n+50)
    print('regular',n,{k:R[k] for k in('paths','finished','torus','distinct','rest')},'pred',2**(n+1)-2*(n+1),'s vals',nsep(R['sols'],C,r),'res',verify(R['sols'],cyc(n),C,r,t),flush=True)

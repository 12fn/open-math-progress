import numpy as np
from branches import *
x0=0.01; z0=0.425197002178; py0=2.622872155395e-02
v,res,g,t,p,c=newton(x0,[z0,py0],'apex',None)
y0,g=initial(x0,v[0],v[1])
P0=phys(y0)
hits=run(y0,g,'apex',8,smax=26)
print("Gamma",g)
for i,(s,Y) in enumerate(hits,1):
    q=phys(Y[:8]); print(i, "s=%.6f t/T*=%.8f"%(s,Y[8]/TSTAR), "x=%+.3e y=%+.3e z=%.8f px=%+.3e py=%+.3e  |d to start|=%.2e |d to Z start|=%.2e"%(q[0],q[1],q[2],q[3],q[4],
      np.linalg.norm(q[:6]-P0[:6]), np.linalg.norm(q[:6]-P0[:6]*np.array([-1,-1,1,-1,-1,1]))))
# min r along whole orbit
sol=solve_ivp(rhs_t,(0,hits[-1][0]),np.concatenate([y0,[0]]),args=(g,),dense_output=True,**TOL)
ss=np.linspace(0,hits[-1][0],200001); rr=np.sum(sol.sol(ss)[:4]**2,axis=0)
print("min r over full orbit", rr.min(), " period T/T* =", hits[-1][1][8]/TSTAR)

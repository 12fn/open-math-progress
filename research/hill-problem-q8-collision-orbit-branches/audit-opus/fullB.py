import numpy as np
from branches import *
beta=0.025; z0=-beta**2
v,res,g,t,p=newtonB(z0,[-4.328938e-05,GSTAR+4.9002e-03])
x0=v[0]; py0=py_from(x0,z0,g)
y0,_=initial(x0,z0,py0); P0=phys(y0)
hits=run(y0,g,'peri',8,smax=26)
for i,(s,Y) in enumerate(hits,1):
    q=phys(Y[:8]); print(i,"t/T*=%.7f"%(Y[8]/TSTAR),"x=%+.2e y=%+.2e z=%+.2e r=%.3e  d0=%.1e dZ=%.1e"%(q[0],q[1],q[2],q[6],
      np.linalg.norm(q[:6]-P0[:6]), np.linalg.norm(q[:6]-P0[:6]*np.array([-1,-1,1,-1,-1,1]))))
sol=solve_ivp(rhs_t,(0,hits[-1][0]),np.concatenate([y0,[0]]),args=(g,),dense_output=True,**TOL)
ss=np.linspace(0,hits[-1][0],400001); A=sol.sol(ss); rr=np.sum(A[:4]**2,axis=0)
zz=A[0]**2-A[1]**2-A[2]**2+A[3]**2
print("min r",rr.min(),"max z",zz.max(),"T/T*",hits[-1][1][8]/TSTAR)

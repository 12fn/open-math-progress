"""Numerical: which attractor is reached at the round-rate point f=2/125 of p3; start = steady state with d of x8 moved to x1."""
from p3_roundrates import *; from scipy.integrate import solve_ivp
xs=np.array([float(a) for a in exact(Q(2,125))]); tot=totals(xs); print('totals',tot,'x*',xs)
def late(d,T=1500):
    y=xs[keep].copy(); y[0]+=d; s=solve_ivp(lambda t,y:rhs(krf,field6(krf,tot,y[None])[0])[keep],(0,T),y,method='LSODA',jac=lambda t,y:jac(krf,field6(krf,tot,y[None])[0]),rtol=1e-10,atol=1e-13,dense_output=True)
    a=s.sol(np.linspace(100,140,2000))[3]; b=s.sol(np.linspace(T-40,T,4000)); return np.ptp(a),b[3].min(),b[3].max(),np.ptp(b[3])
for d in (.1,.5,1,2,3,5,8,12,-1,-2,-4,-xs[0]): print('x1%+g: p2p x5 at t~100: %.4g; at t~1500: %.5g  range [%.5g,%.5g]'%((d,)+(lambda r:(r[0],r[3],r[1],r[2]))(late(d))),flush=True)
for lo,hi in ((3.,5.),(-2.,-3.5)):
    for _ in range(9):
        m=(lo+hi)/2
        if late(m,3000)[3]>1: hi=m
        else: lo=m
    print('threshold on ray x1+d,x8-d between',lo,hi,flush=True)
for d in (2,5): print('T=6000 x1+%g'%d,late(d,6000)[1:],flush=True)

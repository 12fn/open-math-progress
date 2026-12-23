import numpy as np
from scipy.integrate import solve_ivp
b=8/3
for s in (3.9,4.2):
  for r in (1e3,1e4,1e5):
    e=1/np.sqrt(r-1)
    f=lambda t,u:[s*(u[1]-e*u[0]),(1+e*e)*u[0]-e*u[1]-u[0]*u[2],u[0]*u[1]-b*e*u[2],u[0]**2*u[2]/b]
    T=30/e; y=solve_ivp(f,[0,T],[1.5,.3,.5,0],rtol=1e-9,atol=1e-11).y[:,-1]; y[3]=0
    g=lambda t,u:u[0]; g.direction=1
    S=solve_ivp(f,[0,200],y,rtol=1e-11,atol=1e-12,events=g); Y=S.y_events[0]; t=S.t_events[0]
    print(s,r,'N=',(Y[-1][3]-Y[0][3])/(t[-1]-t[0]),flush=True)

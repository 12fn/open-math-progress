"""Referee r6 (floating point, no proof): long-time mean of X^2Z on trajectories, r<=r_H, at corners of the larger range; and r>r_H to see the bound fail."""
import numpy as np
def run(s,b,r,T,N=48,seed=0,dt=None):
    q=r-1; rng=np.random.default_rng(seed); X=rng.normal(size=N)*1.5; Y=X+rng.normal(size=N); Z=1+rng.normal(size=N)*.7
    om=np.sqrt(b*(r+s)); dt=dt or min(.02/ (om/6.28*1+1), .15/(s+b+1), .12/np.sqrt(b*q+q*s+1))
    f=lambda X,Y,Z:(s*(Y-X),(q+1)*X-Y-q*X*Z,b*(X*Y-Z)); n=int(T/dt); I=np.zeros(N); I2=np.zeros(N)
    for i in range(n):
        a=f(X,Y,Z); c=f(X+dt/2*a[0],Y+dt/2*a[1],Z+dt/2*a[2]); d=f(X+dt/2*c[0],Y+dt/2*c[1],Z+dt/2*c[2]); e=f(X+dt*d[0],Y+dt*d[1],Z+dt*d[2])
        g=X*X*Z
        X,Y,Z=[v+dt/6*(a[j]+2*c[j]+2*d[j]+e[j]) for j,v in enumerate((X,Y,Z))]
        if i>n//4: I+=(g+X*X*Z)/2*dt
    I/= (n-n//4-1)*dt; dist=np.abs(X*X-1)+abs(Z-1); return I.max(),I.min(),(dist>1e-3).sum(),n
for s,b in ((60,8/3),(40,8/3),(58,8/3),(17.6,.1),(8,.1),(2.64,.1),(21,.3125),(32,1.),(65,4.),(100,38.),(228,75.),(573,190.),(1503,500.),(1000,500.)):
    rH=s*(s+b+3)/(s-b-1)
    for fr in (.6,.9,.99,1.5):
        T=400/ (np.sqrt(b*(fr*rH+s))/6.28); M=run(s,b,1+fr*(rH-1),T); print('s=%g b=%g (r-1)/(rH-1)=%g  max mean %.4f min %.4f  still moving %d/48 (n=%d)'%(s,b,fr,*M),flush=True)

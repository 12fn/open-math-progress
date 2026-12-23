"""sigma between beta+1 and sigma*(beta): random starts and long runs, normalised mean of x^2 z (numerical evidence only)."""
import numpy as np
rng=np.random.default_rng(1)
def run(s,b,r,n=24,T=400.,Tb=200.):
    q=r-1;e=1/np.sqrt(q);X=rng.normal(size=(3,n))*2;X[2]+=1   # scaled (S) variables, time tau=sqrt(q)... rk4
    def f(X):
        x,y,z=X;return np.array([s*(y-x),(q+1)*x-y-q*x*z,b*(x*y-z)])
    h=0.02*min(1,3*e)/max(1,np.sqrt(s)/3);acc=0;cnt=0
    for k in range(int(T/h)):
        k1=f(X);k2=f(X+h/2*k1);k3=f(X+h/2*k2);k4=f(X+h*k3);X=X+h/6*(k1+2*k2+2*k3+k4)
        if k*h>Tb: acc=acc+X[0]**2*X[2];cnt+=1
    m=acc/cnt;return m.max(),m.min()
for b,ss in ((8/3,(3.6,3.8,3.95,4.05,4.1,4.2,4.4)),(1,(2.05,2.15,2.25,2.4))):
    for s in ss:
        rH=s*(s+b+3)/(s-b-1) if s>b+1 else np.inf
        print(round(b,3),s,'rH %.1f'%rH,[(r,'%.4f/%.4f'%run(s,b,r)) for r in (50,150,400,1000)],flush=True)

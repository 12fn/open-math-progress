# CHECK: positive-matrix form v = A(E) v for every gamma >= 0, general mu, against fixed points of the original map G (sim.py),
# plus threshold rho(A(0)) = rho(DG(0)).
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import numpy as np;from scipy.integrate import solve_ivp;from scipy.optimize import fsolve
sys.path.insert(0,__file__.rsplit('/',1)[0])
from sim import G,phys,R0
def A(n,rho,sig,mu,b,g,E):      # direct ODE integration, original units
    F=phys(n,rho,sig,mu,b,g);Fp,Fs,La=E;Fm=F-Fp-Fs;s=sig+mu;D=rho*F+s;k=b*La;Y=Fp/Fm if Fm else 0
    def f(a,v):
        x0,x1,x2,x3,eta,Kx,Ke=v[:7];p=x0+x1+x2+x3;om=b*mu*np.exp(-mu*a)*(n*s*(1/(mu+g)-1/(mu+g+D))/D*p**(n-1)+(n-1)*x0*p**(n-2)/(mu+g+D))
        m=(n-1)*b*rho*(s+mu+2*k)*mu*np.exp(-mu*a)*p**(n-2)*eta
        return [-rho*F*x0+s*(x1+x2+x3),rho*Fm*x0-(s+k)*x1,rho*Fp*x0+k*x1-(s+b+g)*x2,rho*Fs*x0+g*x2-s*x3,x0-(s+k)*eta,x0-(s+b+g)*Kx,eta-(s+b+g)*Ke,rho*om*Kx,rho*om*Ke,m*Kx,m*Ke]
    v=solve_ivp(f,(0,50/mu),[1.]+[0]*10,method='LSODA',rtol=1e-11,atol=1e-14).y[7:,-1];return v.reshape(2,2),np.array([Y,k])
rng=np.random.default_rng(3);cnt=0;worst=0;kinds=[0,0]
while cnt<25:
    n=int(rng.integers(2,6));rho,sig,b=10**rng.uniform(-.7,1,3);mu=10**rng.uniform(-1,0);g=0. if rng.random()<.3 else 10**rng.uniform(-1.3,.5);q=(n,rho,sig,mu,b,g);R=R0(*q)
    M,_=A(*q,np.zeros(3));rr=max(abs(np.linalg.eigvals(M)));assert abs(rr/R-1)<1e-6,(q,rr,R)
    if R<1.05 or R>30: continue
    F=phys(*q);E=np.array([F*.4,F*.3 if g else 0,(n-1)*.3])
    for _ in range(4000): E2=G(*q,E);d=abs(E2-E).max();E=.5*E+.5*E2
    assert abs(G(*q,E)-E).max()<1e-10 and E[0]>1e-6
    M,v=A(*q,E);err=abs(M@v/v-1).max();worst=max(worst,err);assert err<1e-6,(q,E,err);cnt+=1;kinds[int(g>0)]+=1
assert cnt==25 and min(kinds)>=5 and np.isfinite(worst),kinds
print('matrix form ok on',cnt,'fixed points, (gamma = 0 / gamma > 0:',kinds,'), worst relative error',worst);print('ALL OK')

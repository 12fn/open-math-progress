# Floating-point checks (scipy DOP853, separate from the interval program): point values, gradient at the minimizer,
# signs of dn_i(t)/dD_h along the trajectory (Lemma 2.5), and propositions B, C, D on random coefficients.
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
def solve(D,r,g,al,be,n0,T,l=.02,K=1.,N=None):
    N=len(D);D=np.array(D,float);u=np.concatenate([n0,np.zeros(2*N)]);t=0.;mx=-1e9
    for seg in range(2*N):
        h=seg//2;on=seg%2==0;t1=h+l if on else (h+1 if h<N-1 else T)
        def F(s,u):
            n=u[:2];z=u[2:].reshape(N,2);S=n.sum();a=D[h]/l if on else 0.;tau=s-h
            f=np.array([al[i]*a+2*be[i]*a*a*tau for i in (0,1)])
            dn=np.array([r[i]*n[i]*(1-S/K)-g[i]*n[i]+g[1-i]*n[1-i]-f[i]*n[i] for i in (0,1)])
            J=np.array([[r[0]*(1-(2*n[0]+n[1])/K)-g[0]-f[0],g[1]-r[0]*n[0]/K],[g[0]-r[1]*n[1]/K,r[1]*(1-(n[0]+2*n[1])/K)-g[1]-f[1]]])
            dz=z@J.T
            if on: dz=dz.copy();dz[h]-=[n[i]*(al[i]+4*be[i]*a*tau)/l for i in (0,1)]
            return np.concatenate([dn,dz.ravel()])
        s=solve_ivp(F,(t,t1),u,method="DOP853",rtol=1e-12,atol=1e-15,max_step=(t1-t)/20);u=s.y[:,-1];t=t1
        mx=max(mx,(s.y[2:]/np.tile(s.y[:2],(N,1))).max())
    return u[:2],u[2:].reshape(N,2),mx
if __name__=="__main__":
    exs=[(((.04,.34),(.001,.1),(.003,.05),(.11,.0003),(100/101,1/101)),(0,1),2.,(.5,1.154)),
         (((.04,.34),(.0001,.01),(.003,.5),(.3,.0005),(100/101,1/101)),(1,1),31.,(1.05,1.41))]
    for par,p,T,x in exs:
        n,z,_=solve(x,*par,T);print("point",x,"e",np.dot(p,n),"n",n)
        x=fsolve(lambda x:solve(x,*par,T)[1]@np.array(p),x,xtol=1e-12);n,z,mx=solve(x,*par,T)
        print(" minimizer",x,"e",np.dot(p,n),"grad",z@np.array(p),"max relative dn_i(t)/dD_h over t:",mx,"dn(T)",z.tolist())
    rng=np.random.default_rng(5);bad=0
    for k in range(300): # Proposition B
        g=rng.uniform(.01,.5,2);r=(g.sum())*rng.uniform(0,1,2);r[rng.integers(2)]=g.sum()
        if k%2: n0=np.array([g[1],g[0]])/g.sum()
        else:
            n0=rng.uniform(0,1,2)*np.minimum(1,np.array([g[1]/max(r[0],1e-9),g[0]/max(r[1],1e-9)]));n0/=max(1,n0.sum());n0=np.maximum(n0,1e-6)
        al=np.exp(rng.uniform(-8,0,2));be=np.exp(rng.uniform(-8,-1,2));N=3;D=rng.uniform(0,3,N)*(rng.random(N)<.7)
        n,z,mx=solve(D,r,g,al,be,n0,rng.uniform(N-1+.02,N+8.))
        if z.max()>=0: bad+=1;print("B violated",r,g,al,be,n0,D,z)
    print("Prop B: 300 trials, violations",bad)
    # Proposition C and D: values near the limit
    g=(.2,.2);P=((1e-4,2e-4),g,(.7,.02),(1e-5,2e-5),(.3,.3))
    E=lambda D,P,T:solve(D,*P,T)[0].sum()
    print("C:",{str(D):E(D,P,3.) for D in ((3,0),(0,3),(1.5,1.5),(0,0))})
    P0=((0,0),g,(.7,.02),(0,0),(.3,.3));print("C limit:",{str(D):E(D,P0,3.) for D in ((3,0),(0,3),(1.5,1.5))})
    P=((1e-4,2e-4),(.2,.05),(.1,.1),(.03,.03),(.3,.5));v=np.linspace(0,2,21)
    W=np.array([.3,1.]);best=min((solve((a,b),*P,3.)[0]@W,a,b) for a in v for b in v if a+b<=2+1e-12);print("D grid minimum:",best)

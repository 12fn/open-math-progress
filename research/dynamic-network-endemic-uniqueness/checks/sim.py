# Full p-level ODE system (S hosts by partner counts; free sites of I and R hosts), general gamma, integrated from a
# small seed to steady state; then compared with the renewal fixed point (4.35) evaluated by ODE quadrature.
import sys
if sys.flags.optimize: raise SystemExit('refuse -O')
import numpy as np, itertools
from scipy.integrate import solve_ivp
from scipy.linalg import expm
def phys(n,rho,sig,mu,b,gm):
    s=sig+2*mu; return (-s+np.sqrt(s*s+4*rho*s))/(2*rho)
def sim(n,rho,sig,mu,b,gm,T=4000):
    F=phys(n,rho,sig,mu,b,gm);sm=sig+mu
    S=[c for c in itertools.product(range(n+1),repeat=3) if sum(c)<=n];ix={c:i for i,c in enumerate(S)};m=len(S);C=np.array(S);k0=n-C.sum(1)
    F0=F
    def rhs(t,v):
        P=v[:m];I,Fp,Rr,Fs=v[m:];Fm=(k0*P).sum()/n;den=(C[:,0]*P).sum();L=(C[:,0]*C[:,1]*P).sum()/den if den>0 else 0.;F=Fm+Fp+Fs
        d=-mu*P-b*C[:,1]*P;d[ix[(0,0,0)]]+=mu
        for i,c in enumerate(S):
            def mv(j,rate,dl):
                e=list(c)
                for q,z in dl:e[q]+=z
                f=rate*P[i];d[i]-=f;d[ix[tuple(e)]]+=f
            if k0[i]:
                for q,f in enumerate((Fm,Fp,Fs)): mv(i,rho*f*k0[i],[(q,1)])
            for q in range(3):
                if c[q]: mv(i,sm*c[q],[(q,-1)])
            if c[0]: mv(i,b*L*c[0],[(0,-1),(1,1)])
            if c[1]: mv(i,gm*c[1],[(1,-1),(2,1)])
        inc=(b*C[:,1]*P).sum();incF=(b*C[:,1]*P*k0).sum()/n
        dI=inc-(mu+gm)*I;dF=incF+sm*(I-Fp)-(rho*F+mu+gm)*Fp;dR=gm*I-mu*Rr;dFs=gm*Fp+sm*(Rr-Fs)-(rho*F+mu)*Fs
        return np.r_[d,dI,dF,dR,dFs]
    # start: disease-free stationary S hosts, moved 1e-3 to state with one infected partner: use binomial stationary by integration
    v=np.zeros(m+4);v[ix[(0,0,0)]]=1
    # disease-free stationary with a seed: start from newborns plus 1% infected free hosts
    v[ix[(0,0,0)]]=.7;v[m]=.3;v[m+1]=.3
    r=solve_ivp(rhs,(0,T/mu),v,method='LSODA',rtol=1e-10,atol=1e-14,t_eval=[T/mu*.9,T/mu]);assert r.success
    P=r.y[:m,-1];I,Fp,Rr,Fs=r.y[m:,-1];drift=np.abs(r.y[:,-1]-r.y[:,0]).max()
    L=(C[:,0]*C[:,1]*P).sum()/(C[:,0]*P).sum();return F0,Fp,Fs,L,I,drift,(k0*P).sum()/n+Fp+Fs-F
def G(n,rho,sig,mu,b,gm,E):
    F=phys(n,rho,sig,mu,b,gm);Fp,Fs,L=E;sm=sig+mu;D=rho*F+sm
    M=np.array([[-rho*F,sm,sm,sm],[rho*(F-Fp-Fs),-sm-b*L,0,0],[rho*Fp,b*L,-sm-b-gm,0],[rho*Fs,0,gm,-sm]])
    # x linear; inner integral over a>=a+ done analytically: int mu e^{-mu a}e^{-g(a-a+)}{...}
    g,w=np.polynomial.legendre.leggauss(12);ed=np.r_[0,np.geomspace(1e-3/(D+b+gm),45/mu,50)];h=np.diff(ed)/2;a=(ed[:-1,None]+h[:,None]*(1+g)).ravel();W=(h[:,None]*w).ravel()*mu*np.exp(-mu*a)
    v=np.array([1.,0,0,0]);X=[];t=0
    for z in a: v=expm(M*(z-t))@v;t=z;X.append(v)
    X=np.array(X);p=X.sum(1);x0,x1,x2,x3=X.T
    g1=b*(W*x2*(n*sm/D*(1/(mu+gm)-1/(mu+gm+D))*p**(n-1)+(n-1)*x0*p**(n-2)/(mu+gm+D))).sum()
    return np.array([g1,F-(W*x0*p**(n-1)).sum()-g1,(n-1)*(W*x1*x2*p**(n-2)).sum()/(W*x1*p**(n-1)).sum()])
def R0(*q):
    e=1e-6;J=np.array([(G(*q,e*np.eye(3)[i])-G(*q,-e*np.eye(3)[i]))/(2*e) for i in range(3)]).T;return max(abs(np.linalg.eigvals(J)))
if __name__=='__main__':
    for q in [(2,1.,.5,.2,2.,0.),(3,2.,.3,.1,.8,0.),(3,.7,1.,.05,1.5,.3),(2,3.,.2,.02,1.,.1),(4,1.,.4,.1,.6,.2),(3,1.,.5,.2,.15,0.),(3,1.,.5,.2,.5,.6),(2,1.,.5,.2,1.0,0.),(2,1.,.5,.2,.85,0.)]:
        F,Fp,Fs,L,I,dr,c=sim(*q);E=np.array([Fp,Fs,L]);res=np.abs(G(*q,E)-E).max();r=R0(*q)
        print(q,f'R0={r:.5f} F+={Fp:.6g} F*={Fs:.6g} L={L:.6g} I={I:.5g} residual={res:.1e} drift={dr:.1e} consist={c:.1e}',flush=True)
        assert res<2e-6 and abs(c)<1e-7 and ((I>1e-6)==(r>1))
    print('ALL OK')

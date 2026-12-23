"""Referee: periodic orbits born at the Hopf point (continuation in amplitude, original scaled equations) and long trajectories; check mean(X^2 Z)<=1."""
import numpy as np, warnings; warnings.filterwarnings('ignore')
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
def rhs(t,v,s,b,r):
    X,Y,Z=v[:3]; q=r-1; x2z=X*X*Z; d=2*s-b
    ph=X*X-1+2*s/b*(1-Z); p1=-2*s*(X*X-1+1-Z)
    return [s*(Y-X),r*X-Y-q*X*Z,b*(X*Y-Z),x2z,ph*ph,p1*p1]
def flow(v,T,s,b,r): return solve_ivp(rhs,(0,T),list(v)+[0,0,0],args=(s,b,r),method='DOP853',rtol=1e-11,atol=1e-13).y[:,-1]
def orbits(s,b,amps):
    rH=s*(s+b+3)/(s-b-1); q=rH-1; J=np.array([[-s,s,0],[1,-1,-q],[b,b,-b]],float); ev,V=np.linalg.eig(J)
    i=np.argmax(ev.imag); j=np.argmin(abs(ev.imag)); om=ev[i].imag; v=V[:,i]/np.linalg.norm(V[:,i]); wv=V[:,j].real
    om2=2*s*b*(s+1)/(s-b-1); assert abs(om**2/om2-1)<1e-8
    un=[0.,2*np.pi/om,rH]; out=[]; prev=None
    for a in amps:
        def G(z):
            p=np.array([1,1,1.])+a*v.real+z[0]*wv; return flow(p,abs(z[1]),s,b,z[2])[:3]-p
        g=un if prev is None else [2*u_-w_ for u_,w_ in zip(un,prev)] if False else un
        z,inf,ier,_=fsolve(G,g,full_output=1,xtol=1e-11)
        if ier!=1 or np.abs(G(z)).max()>1e-7 or z[1]<=0 or z[2]<=1.01: break
        if prev is not None and (abs(z[1]/un[1]-1)>.25 or abs(z[2]/un[2]-1)>.15): break   # solver jumped to another object
        prev=un; un=list(z); p=np.array([1,1,1.])+a*v.real+z[0]*wv; f=flow(p,z[1],s,b,z[2])
        out.append((a,z[2]/rH,z[1]*om/2/np.pi,f[3]/z[1],f[5]/f[4]/om2))
    return rH,out
if __name__=='__main__':
    amps=np.concatenate([[.01,.03],np.arange(.06,1.5,.04)]); worst=9
    for s,b in [(10,8/3),(1.5,.1),(2.2,.1),(2.2,.12),(2.6,.2),(2.88,.2),(1.4,1/3),(4,1/3),(6,1),(26,1),(20,1),(16,8/3),(30,8/3),(47.6,8/3),(58,8/3),(65,4),(12,4),(30,10),(33,10),(120,40),(60,40),(100,60),(240,99)]:
        rH,o=orbits(s,b,amps)
        if not o: print(s,b,'no orbit found'); continue
        sub=[t for t in o if t[1]<1]; m=max(t[3] for t in o if t[1]<=1) if sub else float('nan'); fr=max((t[4] for t in sub),default=float('nan')); 
        print('sigma=%g beta=%.4g r_H=%.4g: %d orbits, r/r_H from %.5f to %.5f, largest mean X^2Z (r<=r_H) %.8f, largest <phi\'^2>/(om^2<phi^2>) %.8f, above r_H: %d'%(s,b,rH,len(o),max(t[1] for t in o),min(t[1] for t in o),m,fr,len(o)-len(sub)),flush=True)
        sub and print('      last orbits (amp, r/r_H, T/T_H, mean, freq ratio):',['(%.2f %.4f %.3f %.6f %.4f)'%t for t in o[::6][-3:]]);
        if sub: worst=min(worst,1-m)
    print('smallest 1-mean over orbits with r<r_H: %.3g'%worst)
    print('--- the slow case sigma=2.2 beta=0.1 r=r_H: mean over [0,T], (T)*(mean-1) must stay bounded')
    s,b=2.2,.1; rH=s*(s+b+3)/(s-b-1); rng=np.random.default_rng(5)
    for k_ in range(3):
        v=np.array(list(rng.normal(size=3)));
        line=[]; tot=0; t=0
        for T in (400,1200,4800,12800):
            g=flow(v,T-t,s,b,rH); tot+=g[3]; v=g[:3]; t=T; line.append('T=%d: %.6f (%.3f)'%(T,tot/T,tot-T))
        print('  ',line,flush=True)
    print('--- long trajectories (T=400) for r near r_H, and beyond')
    rng=np.random.default_rng(5)
    for s,b,rr in [(10,8/3,.99),(10,8/3,1.0),(47.6,8/3,.99),(47.6,8/3,.5),(2.2,.1,1.),(60,8/3,1.),(10,8/3,28/ (470/19)),(10,8/3,4.),(10,8/3,8.),(47.6,8/3,2.),(47.6,8/3,4.),(3.0,.2,5.)]:
        rH=s*(s+b+3)/(s-b-1); r=rr*rH; best=-9
        for k_ in range(3):
            v=rng.normal(size=3); f=flow(v,60,s,b,r)[:3]; g=flow(f,400,s,b,r); best=max(best,g[3]/400)
        print('  sigma=%g beta=%.3g r/r_H=%.3f mean X^2Z max over 3 starts %.6f'%(s,b,rr,best),flush=True)

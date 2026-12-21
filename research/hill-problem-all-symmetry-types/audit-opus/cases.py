import numpy as np, sys, time
from math import pi
from shoot import *
from ks import f_rhs
def rhs_t(s,Y,g):
    return np.concatenate([np.array(f_rhs(Y[:8],g),dtype=float),[np.sum(Y[:4]**2)]])
def zd(s,Y,g): return f_phys(Y[:8])[5]
def full(state0, n):
    g=energy_gamma(*state0); Y=np.concatenate([ks_from_phys(*state0),[0.0]])
    sol=solve_ivp(rhs_t,[0,1.5*n+5],Y,args=(g,),method='DOP853',rtol=1e-12,atol=1e-14,events=zd,dense_output=True)
    ev=[(t,y) for t,y in zip(sol.t_events[0],sol.y_events[0]) if t>1e-9][:n]
    ss=np.linspace(0,ev[-1][0],20000); traj=sol.sol(ss)
    return ev, traj
# (label, rotation idx k-guess, p,q, h*, src, tgt, d)
H={}
for line in open('linear.log'):
    if '/' in line and 'h*=' in line:
        t=line.split(); H[(t[0],t[1])]=float(t[3].split('=')[1])
kP={'xi':{1:2.23,3:-3.28},'Y':{1:-3.28,3:2.23}}
def plan(q,fam):
    if q%2: return {'A':(1,1,q),'B':(3,3,q)}[fam]
    if q%4==2: return {'A':(1,3,q//2),'B':(3,1,q//2)}[fam]
    return {'A':(1,3,q//2)}[fam]
def go(rot,frac,fam,x0=1e-3,override=None):
    p,q=map(int,frac.split('/')); h=H[(rot,frac)]
    src,tgt,d = override if override else plan(q,fam)
    k=kP[rot][src]; v0=x0*(k-2*h)/(2*h) if src==1 else x0*(k+2*h)/(2*h)
    t=time.time()
    z0,v0,res,g,minr,pend,out=newton(h,v0,x0,src,tgt,d)
    st=(x0,0,z0,0,v0,0) if src==1 else (0,x0,z0,v0,0,0)
    tag=f"{rot} {frac} fam{fam} P{src}->{'C' if d%2 else 'P'}{tgt} d={d}"
    print(f"{tag}: |res|={np.max(abs(res)):.1e} z0-h*={z0-h:+.3e} v0/x0={v0/x0:+.4f} Gam-g(h*)={g-gam(h):+.3e} target z={pend[2]:+.2e} r={pend[6]:.2e} ({time.time()-t:.0f}s)",flush=True)
    if np.max(abs(res))>1e-8: print("   NOT CONVERGED"); return
    ev,traj=full(st,2*q+1)
    Y0=ks_from_phys(*st); P0=phys(Y0)
    def sym(pv):
        return abs(pv[1])/x0+abs(pv[3])/(abs(pv[3])+abs(pv[4])), abs(pv[0])/x0+abs(pv[4])/(abs(pv[3])+abs(pv[4]))
    T=ev[2*q-1][1][8]
    clos=np.max(abs(phys(ev[2*q-1][1][:8])[:6]-P0[:6]))
    early=min(np.max(abs(phys(ev[2*m-1][1][:8])[:6]-P0[:6])) for m in range(1,q))
    hits=[]
    for j,(s,y) in enumerate(ev[:2*q]):
        pv=phys(y[:8]); s1,s3=sym(pv)
        typ='C' if (j%2==0) else 'P'
        if s1<1e-5: hits.append((typ+'1',y[8]/T))
        if s3<1e-5: hits.append((typ+'3',y[8]/T))
    pos=traj[:4]; 
    X=np.array([phys(traj[:8,i])[:3] for i in range(0,traj.shape[1],10)])
    sv=np.linalg.svd(X-X.mean(0),compute_uv=False)
    minr_full=np.min(np.sum(traj[:4]**2,0))
    from scipy.integrate import quad
    Dh=lambda f: np.sqrt(2/h+h*h*(np.cos(f)**2+np.cos(f)**4))
    qT=q*quad(lambda f: 2*h*np.cos(f)**2/Dh(f),0,pi,epsabs=1e-13)[0]
    print(f"   period T={T:.6f} q*T(h*)={qT:.6f} closure={clos:.1e} nearest earlier P-return={early:.1e} min r={minr_full:.2e} sv={sv[2]:.2e}")
    print(f"   symmetric points over one period (start=P{src} at t=0): {[(a,round(b,4)) for a,b in hits]} +start")
if __name__=='__main__':
    for a in sys.argv[1:]:
        r,f,fam=a.split(':'); 
        if len(fam)>1:  # negative control e.g. A13 = src1 tgt3 d=q
            p,q=map(int,f.split('/')); go(r,f,fam[0],override=(int(fam[1]),int(fam[2]),q if q%2 else q//2))
        else: go(r,f,fam)

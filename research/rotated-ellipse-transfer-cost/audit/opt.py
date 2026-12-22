# Referee optimiser: position angles th1,th2 on physical ellipses + signed angular momentum h of conic through both points.
# Cartesian velocities by the vis-viva/polar formulas. No use of the author's (L,S) variables or of any symmetry.
import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(7)
def orbvel(th,h,ex,ey):
    c,s=np.cos(th),np.sin(th)
    vr=(ex*s-ey*c)/h; vt=(1+ex*c+ey*s)/h
    return vr*c-vt*s, vr*s+vt*c
def cost(P,e,al):
    t1,t2,h=P
    e1=(e*np.cos(al/2),-e*np.sin(al/2)); e2=(e1[0],-e1[1])
    q1=1+e1[0]*np.cos(t1)+e1[1]*np.sin(t1); q2=1+e2[0]*np.cos(t2)+e2[1]*np.sin(t2)
    A=h*h*q1-1; B=h*h*q2-1
    det=np.sin(t2-t1)
    with np.errstate(all='ignore'):
        ex=(A*np.sin(t2)-B*np.sin(t1))/det; ey=(B*np.cos(t1)-A*np.cos(t2))/det
        w1=orbvel(t1,h,ex,ey); w2=orbvel(t2,h,ex,ey)
        v1=orbvel(t1,1.,*e1); v2=orbvel(t2,1.,*e2)
        C=np.hypot(w1[0]-v1[0],w1[1]-v1[1])+np.hypot(w2[0]-v2[0],w2[1]-v2[1])
    return np.where((np.abs(det)>1e-13)&(ex*ex+ey*ey<1),C,1e3)
def best(e,al,N=600000,K=30):
    P=np.vstack([rng.uniform(-np.pi,np.pi,N),rng.uniform(-np.pi,np.pi,N),
       np.where(rng.random(N)<.15,-1,1)*np.exp(rng.normal(0,.5,N))])
    # half of the samples concentrate near h=1 and near-apse contacts at several scales
    m=N//2; sc=10**rng.uniform(-3,0,m)
    base=rng.choice([0,np.pi],m)
    P[0,:m]=base+sc*rng.normal(size=m); P[1,:m]=np.where(rng.random(m)<.8,base,rng.choice([0,np.pi],m))+sc*rng.normal(size=m)
    P[2,:m]=1+10**rng.uniform(-5,0,m)*rng.normal(size=m)
    c=cost(P,e,al); idx=np.argsort(c)[:4000]
    # diverse starts
    pick=[];
    for i in idx:
        if all(np.linalg.norm(P[:,i]-P[:,j])>.02 for j in pick): pick.append(i)
        if len(pick)>=K: break
    b=(9e9,None)
    for i in pick:
        p=P[:,i]
        for r in range(3):
            s=minimize(lambda z:float(cost(z,e,al)),p,method='Nelder-Mead',options=dict(xatol=1e-13,fatol=1e-16,maxiter=4000,maxfev=6000,initial_simplex=p+np.vstack([np.zeros(3),np.eye(3)*[1e-2/(r+1),1e-2/(r+1),1e-3]])))
            p=s.x
        if s.fun<b[0]: b=(float(s.fun),p)
    return b
def simple(e,al):
    a=e*np.sin(al/2); b=e*np.cos(al/2)
    f=lambda z:2*z*abs(z-1)
    pl=f(np.sqrt(1+a)); mi=f(np.sqrt(1-a)) if b*b<1-a else np.inf
    return pl,mi
def M(c):
    v=np.linspace(-1,1,400001); return np.sqrt((1+(1-v*v)*(2/(1+c*v)+1/(1+c*v)**2)).max())
def bounds(e,al):
    a=e*np.sin(al/2); b=e*np.cos(al/2); x=np.sqrt(1-b*b); B=min(simple(e,al)); eps=B/2/(1-e)
    return max(1,B*M(b)/(2*a*(1-eps)*(1-a/x))) if eps<1 else np.inf
if __name__=="__main__":
    print("e alpha | simple+ simple- | best cost | ratio | bound(9) | M(e)/2 | th1 th2 h")
    for ad in (0.1,1,5,20,60,120,180):
        for e in (.05,.2,.5,.724,.9,.9084,.97):
            al=np.radians(ad); c,p=best(e,al); s=simple(e,al)
            print(f"{e:6} {ad:5} | {s[0]:.8f} {s[1]:.8f} | {c:.9f} | {min(s)/c:.6f} | {bounds(e,al):.6f} | {M(e)/2:.6f} | {p[0]:.4f} {p[1]:.4f} {p[2]:.5f}",flush=True)

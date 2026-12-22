# Fly transfers by numerical integration of r''=-mu r/|r|^3 in km,s. Independent check on contact, order, m/s, coast.
import numpy as np, opt
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
mu=398600.
def el(r,v):
    h=r[0]*v[1]-r[1]*v[0]; ev=np.array([v[1]*h,-v[0]*h])/mu-r/np.hypot(*r); return h,ev
def kepl(th,g,A):   # time since periapsis, th continuous in [0,2pi)
    E=2*np.arctan2(np.sqrt(1-g)*np.sin(th/2),np.sqrt(1+g)*np.cos(th/2)); return (E-g*np.sin(E))*np.sqrt(A**3/mu)
def fly(name,e,al,p,t1,t2,h):
    k=np.sqrt(mu/p); E1=np.array([e*np.cos(al/2),-e*np.sin(al/2)]); E2=E1*[1,-1]
    q1=1+E1@[np.cos(t1),np.sin(t1)]; q2=1+E2@[np.cos(t2),np.sin(t2)]
    ex,ey=np.linalg.solve([[np.cos(t1),np.sin(t1)],[np.cos(t2),np.sin(t2)]],[h*h*q1-1,h*h*q2-1])
    g=np.hypot(ex,ey); w=np.arctan2(ey,ex)
    r0=p/q1*np.array([np.cos(t1),np.sin(t1)]); v0=k*np.array(opt.orbvel(t1,1.,*E1)); v0t=k*np.array(opt.orbvel(t1,h,ex,ey))
    A=p*h*h/(1-g*g); T0=2*np.pi*np.sqrt((p/(1-e*e))**3/mu); T=2*np.pi*np.sqrt(A**3/mu)
    dt=(kepl((t2-w)%(2*np.pi),g,A)-kepl((t1-w)%(2*np.pi),g,A))%T
    s=solve_ivp(lambda t,y:np.r_[y[2:],-mu*y[:2]/np.hypot(y[0],y[1])**3],(0,dt),np.r_[r0,v0t],method='DOP853',rtol=1e-13,atol=1e-9)
    r,v=s.y[:2,-1],s.y[2:,-1]; r2=p/q2*np.array([np.cos(t2),np.sin(t2)]); v2=k*np.array(opt.orbvel(t2,1.,*E2))
    H,ev=el(r,v2); 
    print(f"{name}: dv {1e3*np.hypot(*(v0t-v0)):.3f}+{1e3*np.hypot(*(v2-v)):.3f}={1e3*(np.hypot(*(v0t-v0))+np.hypot(*(v2-v))):.3f} m/s, miss {np.hypot(*(r-r2))*1e3:.3g} m, coast/T0 {dt/T0:.4f}, transfer rp {A*(1-g):.0f} ra {A*(1+g):.0f} km, final e {np.hypot(*ev):.7f} rot err {np.degrees(np.arctan2(ev[1],ev[0])-al/2):.1e} deg, burn radii {np.hypot(*r0):.0f} {np.hypot(*r):.0f}, T0 {T0/3600:.2f} h, single burn 2a = {2e3*k*e*np.sin(al/2):.2f} m/s")
al=np.radians(1)
for nm,e,p,t,h0 in(("Molniya-like",.724,26658*(1-.724**2),2.2154,1.00473),("MMS 2B-like",119/131,1.2*6378*(1+119/131),2.6388,1.01265)):
    a=e*np.sin(al/2)
    # antipodal contacts are singular for my conic solve: use pi/2+1e-5 and the exact root L of L^2+L b cos d=q
    d=np.pi/2+1e-5; q=1+e*np.cos(al/2)*np.cos(d)-a*np.sin(d); b=e*np.cos(al/2); B=b*np.cos(d); L=(-B+np.sqrt(B*B+4*q))/2
    fly(nm+" simple(-)",e,al,p,d,-d,1/L)
    s=min((minimize(lambda z:float(opt.cost((sg*z[0],-sg*z[0],z[1]),e,al)),(t,h0),method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-15,initial_simplex=[(t,h0),(t+.02,h0),(t,h0+.002)])).fun,sg) for sg in(1,-1))[1]
    z=minimize(lambda z:float(opt.cost((s*z[0],-s*z[0],z[1]),e,al)),(t,h0),method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-15,initial_simplex=[(t,h0),(t+.02,h0),(t,h0+.002)])).x
    fly(nm+" best",e,al,p,s*z[0],-s*z[0],z[1])
for x in(.2,.1):
    a=x**3; b=np.sqrt(1-x*x); e=np.hypot(a,b); al2=2*np.arctan(a/b); p=7378*(1+e)
    # L=1/h; t=(sx,-b): direction (X,Y)=(-b,-s x)
    fly(f"path x={x}",e,al2,p,np.arctan2(-x,-b),np.arctan2(x,-b),1/(1+x*x))

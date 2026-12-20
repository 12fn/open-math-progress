# Global attack 2: fully nonlinear model, random multistart SLSQP.
# vars: xA yA sA thA xB yB sB thB phi c. Containment: all 4 vertices of each square
# satisfy the 5 pentagon half-planes. Non-overlap: explicit separating line
# (cos phi, sin phi).q = c with A on <= side and B on >= side (equivalent to
# disjoint interiors for convex sets, by hyperplane separation).
import numpy as np, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 1)
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
d=1/(2*np.tan(np.pi/5))
W=np.array([[np.cos(np.radians(a)),np.sin(np.radians(a))] for a in (-90,-18,54,126,198)])
M_claim=1.395256456154985189290030080578
S=np.array([[1,1],[1,-1],[-1,1],[-1,-1]])*0.5
def verts(x,y,s,t):
    e1=np.array([np.cos(t),np.sin(t)]); e2=np.array([-np.sin(t),np.cos(t)])
    return np.array([x,y])+s*(S[:,:1]*e1+S[:,1:]*e2)
def cons(v):
    VA=verts(*v[0:4]); VB=verts(*v[4:8]); n=np.array([np.cos(v[8]),np.sin(v[8])])
    g=[(d-VA@W.T).ravel(),(d-VB@W.T).ravel(),v[9]-VA@n,VB@n-v[9],[v[2],v[6]]]
    return np.concatenate(g)
def viol(v): return max(0,-cons(v).min())
best=(-1,None); vals=[]; t0=time.time()
for k in range(N):
    th=rng.uniform(0,np.pi/2,2); phi=rng.uniform(0,2*np.pi)
    x0=np.array([*rng.uniform(-.5,.5,1),rng.uniform(-.5,.6),rng.uniform(.05,.8),th[0],
                 *rng.uniform(-.5,.5,1),rng.uniform(-.5,.6),rng.uniform(.05,.8),th[1],phi,rng.uniform(-.5,.5)])
    r=minimize(lambda v:-(v[2]+v[6]),x0,jac=lambda v:np.array([0,0,-1,0,0,0,-1,0,0,0.]),
               constraints=[{'type':'ineq','fun':cons}],method='SLSQP',options=dict(maxiter=500,ftol=1e-14))
    v=r.x
    if viol(v)<1e-10:
        val=v[2]+v[6]; vals.append(val)
        if val>best[0]: best=(val,v)
vals=np.array(vals)
print(f"starts={N} feasible_finishes={len(vals)} time={time.time()-t0:.0f}s")
print(f"best = {best[0]:.13f}  claimed M = {M_claim:.13f}  diff = {best[0]-M_claim:.3e}")
print("best config sA,sB,thA,thB(deg):",best[1][2],best[1][6],np.degrees(best[1][3])%90,np.degrees(best[1][7])%90)
print("frac of feasible finishes within 1e-9 of M:",np.mean(np.abs(vals-M_claim)<1e-9))
print("any exceeding M+1e-9 (with viol<1e-10):",np.sum(vals>M_claim+1e-9))
hist=np.unique(np.round(vals,6),return_counts=True)
top=sorted(zip(hist[0],hist[1]),reverse=True)[:10]
print("top distinct local values (rounded 1e-6) and counts:",top)

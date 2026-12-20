# Global numerical search: two squares, free sizes/rotations/positions, in unit equilateral triangle.
# Non-overlap via explicit separating line (exact for convex sets). Maximize s+t.
import numpy as np, sys
from scipy.optimize import minimize
r3=np.sqrt(3.0)
NORM=np.array([[0,-1],[r3/2,.5],[-r3/2,.5]]); OFF=r3/6   # centroid at origin
TARGET=18-10*r3
SG=np.array([[1,1],[1,-1],[-1,1],[-1,-1]])/2.0
def verts(cx,cy,th,s):
    e=np.array([np.cos(th),np.sin(th)]); f=np.array([-e[1],e[0]])
    return np.array([cx,cy])+s*(SG[:,:1]*e+SG[:,1:]*f)
def cons(z):
    cx,cy,ta,s,dx,dy,tb,t,phi,c=z
    A=verts(cx,cy,ta,s); B=verts(dx,dy,tb,t)
    n=np.array([np.cos(phi),np.sin(phi)])
    g=[(OFF-A@NORM.T).ravel(),(OFF-B@NORM.T).ravel(),A@n-c,c-B@n,[s,t]]
    return np.concatenate(g)
def run(seed,N):
    rng=np.random.default_rng(seed); best=-1; bz=None
    for k in range(N):
        z0=np.array([rng.uniform(-.3,.3),rng.uniform(-.25,.35),rng.uniform(0,np.pi/2),rng.uniform(.02,.45),
                     rng.uniform(-.3,.3),rng.uniform(-.25,.35),rng.uniform(0,np.pi/2),rng.uniform(.02,.45),
                     rng.uniform(0,2*np.pi),rng.uniform(-.2,.2)])
        res=minimize(lambda z:-(z[3]+z[7]),z0,jac=lambda z:np.array([0,0,0,-1,0,0,0,-1,0,0.]),
                     constraints=[{'type':'ineq','fun':cons}],method='SLSQP',options={'maxiter':500,'ftol':1e-15})
        z=res.x; v=z[3]+z[7]
        if cons(z).min()>-1e-12 and v>best: best=v; bz=z
    return best,bz
if __name__=='__main__':
    seed=int(sys.argv[1]); N=int(sys.argv[2])
    best,bz=run(seed,N)
    print(f"seed={seed} N={N} best={best:.17f} target={TARGET:.17f} diff={best-TARGET:.3e}")
    print("z=",np.array2string(bz,precision=12))

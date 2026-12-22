"""Search for pulses faster than Theorem 3 says is possible. Needs numpy and scipy.

Each try starts from a random pulse with 2, 3 or 5 pieces and minimises the total time,
subject to the two rotations being met. Theorem 2 is not assumed. Angles in the output are
in degrees, "d" is the offset, "hits" counts the tries that reach the claimed minimum.
"""
import numpy as np, sys
from scipy.optimize import minimize
from scipy.linalg import expm
from multiprocessing import Pool
pi=np.pi
def Q(u,t,z):
    W=np.sqrt(u*u+z*z)+1e-300; h=W*t/2
    return np.cos(h)+0j, np.array([-u,0,-z])*np.sin(h)/W
def mul(p,q): return p[0]*q[0]-p[1]@q[1], p[0]*q[1]+q[0]*p[1]+np.cross(p[1],q[1])
def resid(x,phi,d):
    N=len(x)//2; q=(1.,np.zeros(3))
    for t,u in zip(x[:N],x[N:]): q=mul(Q(u,t,d),q)
    return np.append(np.real(q[1]), np.sin((x[:N]@x[N:]-phi)/2))
def pred(phi,d):
    w=np.sqrt(1+d*d);L=2*pi/w;tau=lambda r:np.sqrt(4*pi*pi-r*r)/d
    psi=phi if phi<2*pi-L else max(phi,2*pi-phi)
    P=2*pi*np.sin(pi/6-np.arctan(d)); 
    return min(tau(psi),L+tau(L-psi)), phi<min(P,2*pi-L), min((tau(phi+0*pi)),tau(2*pi-phi) if 2*pi-phi<=L else 9e9)
def one(a):
    phi,d,N,s=a; r=np.random.default_rng(s); T=pred(phi,d)[0]
    t=r.dirichlet(np.ones(N)*r.choice([.5,1,3]))*T*r.uniform(.6,1.3); u=r.uniform(-1,1,N) if s%2 else r.choice([-1.,1.],N)*.98
    try: o=minimize(lambda x:x[:N].sum(),np.r_[t,u],method='SLSQP',bounds=[(0,None)]*N+[(-1,1)]*N,constraints=dict(type='eq',fun=resid,args=(phi,d)),options=dict(maxiter=300,ftol=1e-12))
    except Exception: return 9e9
    return o.x[:N].sum() if np.abs(resid(o.x,phi,d)).max()<1e-8 else 9e9
if __name__=="__main__":
    D=pi/180
    with Pool(8) as p:
        for phi,d in [(pi/300,.2),(6.9*D,.2),(7.1*D,.2),(32.5*D,.4607),(33.5*D,.4607),(25*D,.4607),(30*D,.55),(5*D,.55),(4*D,.53),(20*D,.35),(24*D,.35),(pi/2,.2),(pi/2,1.),(pi,.3),(pi,1.5),(pi/3,2.5),(200*D,.3)]:
            m,ins,c=pred(phi,d); v=np.array(sum([p.map(one,[(phi,d,N,1000*N+s) for s in range(150)],chunksize=5) for N in (2,3,5)],[]))
            print("phi %7.3f deg d %.4f inside %5s  const %.6f  claimed min %.6f  best found %.6f  hits %d %s"%(phi/D,d,ins,c,m,v.min(),(v<m+1e-6).sum(),"FASTER!" if v.min()<m-1e-6 else ""),flush=True)
    # direct matrix check of the two-piece pulse at random points in the region
    ex=np.array([[0,0,0],[0,0,1],[0,-1,0.]]);ez=np.array([[0,1,0],[-1,0,0],[0,0,0.]]);r=np.random.default_rng(3);w_=0;n=0
    while n<500:
        d=r.uniform(.01,.577);phi=r.uniform(0,.6);
        if not pred(phi,d)[1]: continue
        L=2*pi/np.sqrt(1+d*d);R=phi-L;t=np.sqrt(4*pi*pi-R*R)/d;n+=1; assert abs(R/t)<1
        for z,X in((0,expm(phi*ex)),(d,np.eye(3))): w_=max(w_,abs(expm(t*(R/t*ex+z*ez))@expm(L*(ex+z*ez))-X).max(), )
        assert L+t<pred(phi,d)[2]
    print("matrix check, 500 points in region, worst error",w_)

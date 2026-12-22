# Section 2.4: NFW plus constant shear 0.1. Five preimages of an aligned source, no Einstein ring.
from fast import *
from scipy.optimize import root
L=Lens(3.,5.9).setup(); sh=0.1; S=np.diag([1-sh,1+sh])
def F(x): r=np.hypot(*x); return S@x-L.kK(r)[1]*x
def J(x):
    r=np.hypot(*x);k,K=L.kK(r);e=x/r; return S-K*np.eye(2)-2*(k-K)*np.outer(e,e)
def sol(x,y):
    for _ in range(60):
        d=np.linalg.solve(J(x),F(x)-y); x=x-d
        if np.hypot(*d)<1e-15*np.hypot(*x): break
    return x
def ring(q,t): return brentq(lambda r:1+q-L.kK(r)[1],1e-3,20)
rx=ring(-sh,0);ry=ring(sh,0)
P=[np.array(v) for v in ((rx,0.),(-rx,0.),(0.,ry),(0.,-ry))]
det=lambda x:1/np.linalg.det(J(x))
V=sum(det(sol(p,np.zeros(2))) for p in P); print('V',V)
for y0 in (1e-2,1e-3,1e-4,1e-6,1e-8,1e-10,1e-13):
    for th in (.3,1.2):
        y=y0*np.array([np.cos(th),np.sin(th)]);t=-np.log(y0)
        r=y0
        for _ in range(100): r=y0/(L.kK(r)[1]-1)
        w=sol(-r*y/y0,y); lr=np.log(1/np.hypot(*w)); ev=np.linalg.eigvalsh(-J(w))/lr
        reg=sum(det(sol(p,y)) for p in P); print('y',y0,th,'(I-V)A^2t^2 %.5f regular part-V %.2e central %.4e eig/log(1/r) %s'%((reg-V+det(w))*(L.A*t)**2,reg-V,det(w),ev))

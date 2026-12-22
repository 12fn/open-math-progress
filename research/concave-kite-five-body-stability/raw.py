"""Independent floating checks. Solve for both masses and rotation
from four Newton accelerations. Use raw Cartesian fields, no axis Hessian."""
import os
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[name]='1'
import numpy as np
from math import sqrt
from csv import reader
def setup(a,b,N):
    P=np.array([[-1.,-a],[0.,b],[1.,-a],[0.,0.]])
    def forces(v,m):
        F=np.zeros((4,2))
        for i in range(4):
            for j,mj in enumerate([1.,v,1.,m]):
                if i!=j:
                    r=P[j]-P[i]
                    F[i]+=mj*r/np.linalg.norm(r)**3
        return F
    U=forces(0,0)
    col=np.tile([0,1.],(4,1))
    L=np.stack([(forces(1,0)-U).ravel(),(forces(0,1)-U).ravel(),P.ravel(),-col.ravel()],axis=1)
    v,m,w,D=np.linalg.lstsq(L,-U.ravel(),rcond=None)[0]
    assert np.max(abs(forces(v,m)+w*P-D*col))<1e-8
    masses=np.array([1,v,1,m])
    assert min(masses)>0
    center=np.average(P,weights=masses,axis=0)
    assert abs(center[1]*w-D)<1.e-8
    if not N: w,center=1.,np.zeros(2)
    def field(q):
        R=P-q[...,None,:]
        return q-center+(R*(masses/np.linalg.norm(R,axis=-1)**3)[...,None]).sum(axis=-2)/w
    return field
def jac(f,q,h=2.e-5):
    return np.stack([(f(q+d)-f(q-d))/(2*h) for d in np.eye(2)*h],axis=-1)
def check(a,b,N,l,r,stable):
    f=setup(a,b,N)
    def F(y):return f(np.array([0.,y]))[1]
    assert F(l)<0<F(r)
    for i in range(52):
        y=(l+r)/2
        if F(y)>0:r=y
        else:l=y
    q=np.array([0.,y])
    assert np.linalg.norm(f(q))<1.e-11
    J=np.block([[np.zeros((2,2)),np.eye(2)],[jac(f,q),np.array([[0,2],[-2,0]])]])
    E=np.linalg.eigvals(J)
    print(('Newton' if N else 'Printed'),a,b,f'y {y:.12f}',E)
    assert (max(abs(E.real))<1.e-7)==stable
check(.1,1.006,1,-2.,-.2,True)
check(.1,1.006,0,-8.,-.2,True)
check(.1,1.09,0,-2.,-.2,False)
check(1.67735,1.9,0,-5.,-2.,False)
check(.51073612795,1.22,0,-.821190,-.821176,True)

# Sample whole-plane Newton iterations. Numerical search only.
@np.errstate(divide="ignore",invalid="ignore")
def solve(f,scale):
    grid=np.linspace(-1,1,13)
    q=np.array([[scale*x,scale*y] for x in grid for y in grid if x or y])
    for _ in range(26):
        J=jac(f,q)
        F=f(q)
        det=J[:,0,0]*J[:,1,1]-J[:,1,0]*J[:,0,1]
        h=np.column_stack((J[:,1,1]*F[:,0]-J[:,0,1]*F[:,1],
                           J[:,0,0]*F[:,1]-J[:,1,0]*F[:,0]))/det[:,None]
        q-=h/np.maximum(1.,np.linalg.norm(h,axis=1)/scale)[:,None]
    q=q[np.isfinite(q).all(axis=1)]
    ok=np.linalg.norm(f(q),axis=1)<1.e-9
    J=jac(f,q)
    B=4-np.trace(J,axis1=1,axis2=2)
    C=np.linalg.det(J)
    keep=ok & (C>1.e-7) & (B>0) & (B*B-4*C>1.e-7)
    return q[keep]
cols={}
with open('columns.csv') as file:
    rr=reader(file);next(rr)
    for line in rr:
        N,i,s,l,h=map(int,line)
        cols.setdefault((N,i),[]).append((s,l/1e12,h/1e12))
with open('sample.csv','w') as out:
    print('newton,a,t,below,other_axis,off_axis',file=out)
    for N in [1,0]:
        counts=np.zeros(3,dtype=int)
        checked=0
        for a in [.02,.1,.3,.51,.575,.58,.8,1.,1.3,1.6,1.72]:
            for t in [.0008,.0016,.003,.005,.008,.012,.016,.019,.022,.026,.03,.05,.1,.3,.6,.9,.99]:
                b=(1-t)*sqrt(1+a*a)+t*(sqrt(3)-a)
                f=setup(a,b,N)
                q=solve(f,2 if N else max(2.,(.45/t)**(1/3)))
                axis=abs(q[:,0])<1.e-6
                hit=np.array([np.any(axis & (q[:,1]<-a)),np.any(axis & (q[:,1]>=-a)),np.any(~axis)])
                counts+=hit
                print(N,a,t,*map(int,hit),sep=',',file=out)
                col=cols.get((N,int(a/sqrt(3)*2048)),[])
                statuses=[s for s,l,h in col if l<=t<=h]
                if 0 not in statuses:
                    assert bool(1 in statuses)==bool(hit[0]),(N,a,t,q,statuses)
                    checked+=1
        print('Newton' if N else 'Printed','of 187 shapes, stable candidate counts by location',counts,'definite column checks',checked)

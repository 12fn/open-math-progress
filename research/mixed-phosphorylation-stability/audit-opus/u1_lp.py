"""LP search: V(z)=sum c_i |l_i.z|, z=(a,b,m)=(d x7,d x9,d(x8+x9)), nonincreasing for all d,f,g>=0 (f<=P optional)."""
import itertools,numpy as np,sys
from math import gcd
from scipy.optimize import linprog
R=int(sys.argv[1]); Pm=2063/450
A0=np.array([[-1.9,0,0],[0,-101,0],[.9,-100,0]]);Ad=np.array([[-100.,-100,0],[0,0,0],[0,0,0]]);Ag=np.array([[0,0,0],[-3.,-3,0],[0,0,0]]);Af=np.array([[0,0,0],[0,-3.,3],[0,0,0]])
L=[v for v in itertools.product(range(-R,R+1),repeat=3) if any(v) and next(x for x in v if x)>0 and gcd(gcd(*v[:2]),v[2])==1]
L=np.array(L); n=len(L)
# rays = intersections of plane pairs; near each ray, chambers = all sign choices on planes containing the ray, in cyclic order
rays=set()
for i,j in itertools.combinations(range(n),2):
    c=np.cross(L[i],L[j])
    g=np.gcd.reduce(c)
    if g: rays.add(tuple(c//g))
rays=np.array(sorted(rays)); rays=np.vstack([rays]) # V even: one sign suffices
print(n,'directions',len(rays),'rays')
mats=[A0,Ad,Ag,Af]; rows=[[] for _ in mats]
G=[]
for r in rays:
    s=np.sign(L@r); Z=np.where(s==0)[0]
    for k,A in enumerate(mats):
        w=A@r; rows[k].append(s*(L@w)+(s==0)*abs(L@w))   # one-sided derivative of V along A r: exact upper-right Dini derivative
# Dini derivative at z in direction Az; at interior points of chambers it is linear, extreme-ray gradients bounded by the ray's Dini max?
# the full chamber condition: gradient of the chamber applied at each of its rays; at ray r all adjacent chambers' gradients:
A_ub=[]
rng=np.random.default_rng(0)
for r in rays:
    s=np.sign(L@r); Z=np.where(s==0)[0]; e1=np.linalg.svd(r[None].astype(float))[2][1:]
    ang=np.sort(np.concatenate([np.array([np.arctan2(*(e1@L[i])[::-1])+np.pi/2,np.arctan2(*(e1@L[i])[::-1])-np.pi/2])%(2*np.pi) for i in Z]))
    ang=ang[np.r_[True,np.diff(ang)>1e-9]]; mid=(ang+np.r_[ang[1:],ang[0]+2*np.pi])/2
    for t in mid:
        p=np.cos(t)*e1[0]+np.sin(t)*e1[1]; q=s.copy().astype(float); q[Z]=np.sign(L[Z]@p)
        G.append((q,r))
        for A in ([A0,Ad,Ag,Af] if len(sys.argv)<3 else [A0,Ad,Ag,A0+Pm*Af]): A_ub.append(q*(L@(A@r)))
A_ub=np.array(A_ub); A_ub=np.unique(np.round(A_ub,9),axis=0); print('constraints',A_ub.shape)
# maximise coercivity: sum c=1, V>=eps at |z|=1 test rays
B=[-np.abs(L@(r/np.linalg.norm(r))) for r in rays]
res=linprog(np.r_[np.zeros(n),-1],A_ub=np.vstack([np.c_[A_ub,np.zeros(len(A_ub))],np.c_[np.array(B),np.ones(len(B))]]),b_ub=np.zeros(len(A_ub)+len(B)),A_eq=[np.r_[np.ones(n),0]],b_eq=[1],bounds=[(0,None)]*n+[(None,None)],method='highs')
print(res.message,res.fun)
if res.status==0:
    for i in range(n):
        if res.x[i]>1e-9: print(L[i],res.x[i])

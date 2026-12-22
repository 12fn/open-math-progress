"""Eigenvectors of the actual simple graphs."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def build(k,s,post):
    E=[(0,3),(3,2),(2,1)]+([(0,1)] if post else [])
    c4=list(range(4,4+k));c6=list(range(4+k,4+2*k));lv=range(4+2*k,4+2*k+s)
    for hub,c in((0,c4),(2,c6)):
        q=[hub]+c; E+=[(q[i],q[j]) for i in range(len(q)) for j in range(i)]
    E+=[(1,v) for v in lv]
    n=4+2*k+s; a=np.array(E); assert len({tuple(sorted(e)) for e in E})==len(E)
    A=sp.coo_matrix((np.ones(len(a)),(a[:,0],a[:,1])),(n,n)).tocsr(); return A+A.T
def vec(A):
    n=A.shape[0]
    if n<900:
        w,v=np.linalg.eigh(A.toarray()); x=v[:,-1]
    else:
        lam,v=sla.eigsh(A,k=1,which='LA',tol=1e-15,ncv=60); x=v[:,0]
        I=sp.identity(n,format='csc'); lu=sla.splu(A.tocsc()-(lam[0]+1e-7)*I)
        for _ in range(4): x=lu.solve(x); x/=np.linalg.norm(x)
    x=x*np.sign(x[0]); assert x.min()>0; return x/x[0]
def status(k,s):
    x=vec(build(k,s,0));y=vec(build(k,s,1)); drop=(y>y[1]+1e-12).sum()-(x>x[1]+1e-12).sum()
    r=x[4]<x[1] and y[1]<y[4]
    return ('none' if not r else 'bottom' if x[1]<1 else 'top'),x[1],x[4],y[1],y[4],drop
from my_stars import table2   # [Changed for publication: the table is rebuilt, not copied.]
for q in [(4,7),(5,13)]+table2()+[(77,5249),(78,5391),(80,5680),(82,5977),(84,6282),(64,3580),(100,8995)]:
    r=status(*q); print(q,r[0],'x1/x0=%.10f x4/x0=%.10f post x1=%.10f x4=%.10f'%r[1:5],'drop',r[5],'OK' if r[5]==q[0] else 'DROP!=k')

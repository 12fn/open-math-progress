"""Numerical: where on the Table 1 Hopf surface is l1>0? size measured by relative scaling."""
import warnings; warnings.filterwarnings('ignore')
from n1_scan import *
rng=np.random.default_rng(2); s=surface(T1,6000,rng,-1,5)
print(len(s),(s[:,0]>0).sum())
def rel(r):
    # cubic coefficient for relative amplitude of x5: scale so |v_5|/x5=1
    L,om,q,k,f=r[:5]; x=steady(T1,q,k,f); A=jac(T1,x); w,V=np.linalg.eig(A); i=np.argmin(abs(w.real)+1e9*(w.imag<=0)); v=V[:,i]
    return L*(x[4]/abs(v[3]))**2
R=np.array([rel(r) for r in s]); o=np.argsort(-R); np.set_printoptions(precision=5,linewidth=180,suppress=False)
print(np.c_[R[o],s[o]][:10])
p=s[:,0]>0; print('positive region: q',s[p,2].min(),s[p,2].max(),'k',s[p,3].min(),s[p,3].max(),'P',s[p,6].min(),s[p,6].max(),'S/P',(s[p,7]/s[p,6]).min(),(s[p,7]/s[p,6]).max(),'K',s[p,5].min())

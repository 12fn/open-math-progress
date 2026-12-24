"""Test of Theorem 14, and evidence beyond it, in floating point with another construction (sparse matrices, linear solves at 34 frequencies, 16 for nine sites):
all mean rates 1, L = 1 to 9. The largest eigenvalue of the Hermitian part of g_i (iw-A)^{-1} Q_j pi is 0 up to rounding, with the vector (1,...,1): no gain to second order."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
def build(L):
    n=1<<L;Q=[];x=np.arange(n)
    for k in range(L+1):
        ok=np.ones(n,bool)
        if k>0:ok&=(x>>(k-1))&1==1
        if k<L:ok&=(x>>k)&1==0
        s=x[ok];t=s-((1<<(k-1)) if k else 0)+((1<<k) if k<L else 0);o=np.ones(len(s))
        Q.append(sp.csc_matrix((np.r_[o,-o],(np.r_[t,s],np.r_[s,s])),(n,n)))
        if k==0:e0=ok.astype(float)
    return Q,e0
for L in range(1,10):
    Q,e0=build(L);n=1<<L;A=sum(Q).tocsc()
    lu=sl.splu(A[1:,1:].tocsc());p=np.r_[1,lu.solve(-A[1:,0].toarray().ravel())];p/=p.sum();J=e0@p
    h=np.r_[0,lu.solve(J-e0[1:],'T')];assert abs(h@A+e0-J).max()<1e-9
    g=np.array([h@q+(e0 if k==0 else 0) for k,q in enumerate(Q)]);q=np.array([x@p for x in Q]).T
    best=(-9,);I=sp.eye(n,format='csc')
    for w in np.r_[1e-3,np.geomspace(.01,100,33 if L<9 else 15)]:
        X=sl.splu((1j*w*I-A).tocsc()).solve(q.astype(complex));M=g@X/J;ev,V=np.linalg.eigh((M+M.conj().T)/2)
        if ev[-1]*max(1,w*w)>best[0]:best=(ev[-1]*max(1,w*w),w,ev[-1],ev[0],V[:,-1])
    assert best[0]<1e-12 and np.ptp(np.abs(best[4]))<1e-6,'a positive eigenvalue at equal rates'
    print('%d sites: J = %.5f, largest eigenvalue below 1e-12, its vector has equal entries'%(L,J),flush=True)
print('CHECK PASSED')

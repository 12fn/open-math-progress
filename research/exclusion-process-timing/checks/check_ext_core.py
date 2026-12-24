"""Master equation of the open exclusion process in floating point (library of check_ext.py and check_entry.py)"""
import sys
if not __debug__:raise SystemExit('do not run with -O: it switches the checks off')
if len(sys.argv)>1 and __name__=='__main__':raise SystemExit('unknown argument')
import numpy as np,itertools
from scipy.linalg import expm
def gen(r):
    L=len(r)-1;S=list(itertools.product((0,1),repeat=L));I={s:i for i,s in enumerate(S)};n=len(S);M=np.zeros((n+1,n+1))
    for s in S:
        for k in range(L+1):
            if (k==0 or s[k-1]) and (k==L or not s[k]):
                t=list(s)
                if k:t[k-1]=0
                if k<L:t[k]=1
                j=I[s];M[I[tuple(t)],j]+=r[k];M[j,j]-=r[k];M[n,j]+=r[k]*(k==L)
    return M
def cur(ph):
    P=np.eye(2**(len(ph[0][0])-1)+1);T=0
    for r,t in ph:P=expm(gen(r)*t)@P;T+=t
    n=len(P)-1;A=P[:n,:n]-np.eye(n);A[-1]=1;b=np.zeros(n);b[-1]=1;x=np.linalg.solve(A,b);J=P[n,:n]@x/T;assert np.isfinite(J) and J>0;return J
def av(ph):
    T=sum(t for _,t in ph);return cur([(sum(np.array(r,float)*t for r,t in ph)/T,1.)])
if __name__=='__main__':
    J=cur([((1,1,1,1),1.)]);print('three sites, all rates 1:',J);assert abs(J-5/14)<1e-12;print('CHECK PASSED')

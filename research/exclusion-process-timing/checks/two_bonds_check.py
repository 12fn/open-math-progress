"""Test of Theorem 10 in floating point, from the definition (chain on bit masks, matrix exponentials of schedules that are constant on 64 or 256 pieces, exits counted at the last bond).
(1) The four exact coefficients of two_bonds_exact.py from finite amplitudes. (2) Every pair {j,k} for 3 <= L <= 6: a schedule that varies only these two bonds and has a gain.
chain, current and gain are also used by storage_check.py, one_inner_bond_check.py and pulses_check.py."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and len(sys.argv)>1: raise SystemExit('unknown argument')
import numpy as np
from scipy.linalg import expm
def chain(L):
    n=1<<L;U=[]
    for k in range(L+1):
        M=np.zeros((n+1,n+1))
        for s in range(n):
            occ=lambda i:(s>>(i-1))&1
            if k>0 and not occ(k):continue
            if k<L and occ(k+1):continue
            t=s-(1<<(k-1) if k else 0)+(1<<k if k<L else 0);M[t,s]+=1;M[s,s]-=1
            if k==L:M[n,s]+=1
        U.append(M)
    return np.array(U)
def current(U,phases):
    n=U.shape[1]-1;P=np.eye(n+1);T=0.
    for r,t in phases:P=expm(np.tensordot(np.asarray(r,float),U,1)*t)@P;T+=t
    M=P[:n,:n]-np.eye(n);M[0]=1;b=np.zeros(n);b[0]=1;x=np.linalg.solve(M,b);x=np.linalg.solve(M,b)+np.linalg.solve(M,b-M@x);return P[n,:n]@x/T
def gain(U,r,v,w,d,N=64):
    r=np.array(r,float);v=np.array(v,float);T=2*np.pi/w;ph=[(r*(1+d*v*np.cos(2*np.pi*(i+.5)/N)),T/N) for i in range(N)]
    assert min(x.min() for x,_ in ph)>0 and np.allclose(sum(x for x,_ in ph)/N,r,rtol=1e-13)
    a=current(U,ph);b=current(U,[(r,T)]);return a,b
from two_bonds_exact import CASES
B={p:(tuple(map(float,r)),v,w) for p,(r,v,w,_) in CASES.items()}
C={p:float(x[3]) for p,x in CASES.items()}
if __name__=='__main__':
    for p,(r,v,w) in B.items():
        U=chain(3);d=.4/max(map(abs,v));a,b=gain(U,r,v,w,d,256);a2,_=gain(U,r,v,w,d/2,256);c1,c2=(a-b)/d**2,(a2-b)*4/d**2;c=(4*c2-c1)/3;print(p,'c',c,'exact',C[p]);assert abs(c/C[p]-1)<.03,'coefficient of two varying bonds from the definition'
    R=1e6;worst=9;pairs=0
    for L in range(3,7):
        U=chain(L)
        for j in range(L+1):
            for k in range(j+1,L+1):
                D=k-j;r=[R]*(L+1);v=[0]*(L+1)
                def put(base,at,mirror):
                    q,x,w=B[base];q,x=(q[::-1],x[::-1]) if mirror else (q,x)
                    r[at:at+4]=q;v[at:at+4]=x;return w
                if D==1:w=put((0,1),j,0) if L-k>=2 else put((0,1),k-3,1) if j>=2 else put((1,2),0,0)
                elif D==2:w=put((0,2),j,0) if L-k>=1 else put((0,2),k-3,1)
                elif D==3:w=put((0,3),j,0)
                else:
                    ep=.003;r[j:k+1]=[ep,D*D]+[1]*(D-3)+[D*D,ep];v[j]=1;v[k]=-1;w=.5
                assert [i for i in range(L+1) if v[i]]==[j,k]
                a,b=gain(U,r,v,w,.9/max(map(abs,v)));worst=min(worst,a/b-1);assert a/b-1>1e-6,'no gain for a pair of bonds';pairs+=1
    assert pairs==52 and 4.9e-5<worst<4.91e-5,'number of pairs, or smallest gain';print('%d pairs with 3 to 6 sites, all with a gain, the smallest %.3e'%(pairs,worst));print('CHECK PASSED')

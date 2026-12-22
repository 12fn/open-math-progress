import numpy as np, itertools, sympy as sp
from fractions import Fraction
rng=np.random.default_rng(7)
def comm(As):
    # recursive Laplace expansion on first factor (paper's (1.1)); independent of Leibniz sum
    if len(As)==0: return None
    if len(As)==1: return As[0]
    s=0
    for i,A in enumerate(As):
        s=s+(-1)**i*A@comm(As[:i]+As[i+1:])
    return s
def Mof(As,n,dt):
    M=np.zeros((n*n,n*n),dtype=dt)
    for j in range(n):
        for i in range(n):
            E=np.zeros((n,n),dtype=dt);E[i,j]=1
            M[:,i+n*j]=comm(list(As)+[E]).flatten(order='F')
    return M
def Pm(n):
    P=np.zeros((n*n,n*n))
    for i in range(n):
        for j in range(n):P[j+n*i,i+n*j]=1
    return P
worst={}
for n in (2,3,4):
  for k in range(0,6):
    for cplx in (0,1):
      for low in (0,1):
        for _ in range(6):
            As=[rng.integers(-2,3,(n,n)).astype(complex if cplx else float)+(1j*rng.integers(-2,3,(n,n)) if cplx else 0) for _ in range(k)]
            if low and k>1: As[-1]=As[0]@As[0]
            M=Mof(As,n,complex if cplx else float); sc=max(1,abs(M).max()); M=M/sc
            X=np.linalg.pinv(M,rcond=1e-9); P=Pm(n)
            for q in (0,1,2):
                Y=np.linalg.matrix_power(X,2*q+1); m=abs(Y*P).max()/max(1e-300,abs(Y).max()) if abs(Y).max()>0 else 0
                key=(n,k); worst[key]=max(worst.get(key,0),m)
for k,v in sorted(worst.items()):print("n,k",k,"max masked/|Y|max over q=0,1,2: %.2e"%v)
# exact 2x2 census, k=2, all 256 ordered binary pairs, cube
def pinv_exact(M):
    M=sp.Matrix(M); r=M.rank()
    if r==0:return sp.zeros(M.cols,M.rows)
    C,F=M.rank_decomposition(); return F.T*(F*F.T).inv()*(C.T*C).inv()*C.T
B=[np.array(b).reshape(2,2) for b in itertools.product((0,1),repeat=4)]
P=Pm(2).astype(int);bad=off=0
for A in B:
    for C in B:
        M=Mof([A,C],2,int);X=pinv_exact(M);Y=X**3
        f=[(i,j) for i in range(4) for j in range(4) if P[i,j] and Y[i,j]!=0]
        bad+=bool(f);off+=any(i!=j for i,j in f)
print("census",bad,off)
E=lambda i,j:np.array([[int((a,b)==(i,j)) for b in (1,2)] for a in (1,2)])
M=Mof([E(1,2),E(2,1)],2,int);X=pinv_exact(M);print(M.tolist(),[ (X**(2*q+1))[0,0] for q in range(4)])
M=Mof([E(2,2),E(1,1)+E(1,2)],2,int);X=pinv_exact(M);print(M.tolist(),X.tolist(),"cube[2,3]",(X**3)[1,2])
M=Mof([E(1,2)],2,int);X=pinv_exact(M);print("k=1 square",(X**2).tolist(),"mask",[(i,j) for i in range(4) for j in range(4) if P[i,j] and (X**2)[i,j]!=0])

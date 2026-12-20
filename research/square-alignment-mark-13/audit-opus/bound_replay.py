# Independent re-derivation of the upper-bound certificates (proof.md "Proof of the upper bounds").
# Builds the homogeneous quadratic B(y) from the spec with exact rationals, scales to an integer
# matrix M, and proves M positive definite by: float Cholesky of (M - delta*D) -> integer L,
# exact residual E = S*M - L L^T, check E strictly diagonally dominant with positive diagonal.
# Then checks U < (b*+1) W  => every mark has Q <= b*.
import sys, itertools
from fractions import Fraction as F
import numpy as np
n=int(sys.argv[1]); bstar=int(sys.argv[2])
N=n*n; u=N  # 0-based: y_0..y_{N-1}, u at index N
def dec(s):
    a,b=(s.split('.')+[''])[:2]; b=(b+'0'*14)[:14]; assert len(s.split('.')[-1])<=14
    return int(a)*10**14+int(b)   # in units of 1e-14
U=None; L={}; Bt={}; C=[]
for ln in open('../base/certificates/%d.bound'%n):
    t=ln.split()
    if not t: continue
    if t[0]=='U': assert t[1]=='0' and t[2]=='0'; U=dec(t[3])
    elif t[0]=='L': L[(int(t[1]),int(t[2]))]=dec(t[3])
    elif t[0]=='B': Bt[(int(t[1]),int(t[2]))]=dec(t[3])
    elif t[0]=='C': C.append((dec(t[1]),[int(x) for x in t[2:]]))
    else: raise ValueError(ln)
assert all(v>=0 for v in L.values()) and all(w>=0 for w,_ in C)
for w,v in C: assert len(v)%2==1 and all(1<=abs(j)<=N+1 for j in v)
W=sum(L.values())
# quadratic form as dict Q[(i,j)] with i<=j, value = coefficient of x_i x_j (Fraction, units 1e-14)
Q={}
def add(i,j,c):
    if i>j: i,j=j,i
    Q[(i,j)]=Q.get((i,j),0)+c
# R_i = (u+y_i)/2
def addRR(i,j,c):  # c * R_i R_j = c/4 (u+y_i)(u+y_j)
    c=F(c,4); add(u,u,c); add(u,j,c); add(i,u,c); add(i,j,c)
add(u,u,U)
# -W p, p = sum u(u+y_i)/2
for i in range(N): add(u,u,F(-W,2)); add(u,i,F(-W,2))
# lambda_ab * mean over O_ab of A_h, A_h=sum_x R_x R_{x+h}
for (a,b),lam in L.items():
    assert a>=b>=0 and 0<a<n
    O=set()
    for (p,q) in [(a,b),(b,a)]:
        for s1 in (1,-1):
            for s2 in (1,-1): O.add((s1*p,s2*q))
    for (h1,h2) in O:
        for r in range(n):
            for c in range(n):
                r2,c2=r+h1,c+h2
                if 0<=r2<n and 0<=c2<n: addRR(r*n+c,r2*n+c2,F(lam,len(O)))
# beta_i (y_i^2 - u^2)
for r in range(n):
    for c in range(n):
        d=sorted([min(r,n-1-r),min(c,n-1-c)],reverse=True)
        be=Bt.get(tuple(d),0)
        add(r*n+c,r*n+c,be); add(u,u,-be)
# cuts: -(w/8) sum_g (l_gv^2 - u^2)
syms=[lambda r,c:(r,c),lambda r,c:(c,n-1-r),lambda r,c:(n-1-r,n-1-c),lambda r,c:(n-1-c,r),
      lambda r,c:(r,n-1-c),lambda r,c:(n-1-r,c),lambda r,c:(c,r),lambda r,c:(n-1-c,n-1-r)]
assert len({tuple(g(r,c) for r in range(n) for c in range(n)) for g in syms})==8
for w,v in C:
    for g in syms:
        vec={}
        for j in v:
            k=abs(j)-1
            if k==N: idx=u
            else:
                r,c=divmod(k,n); r2,c2=g(r,c); idx=r2*n+c2
            vec[idx]=vec.get(idx,0)+(1 if j>0 else -1)
        cc=F(-w,8)
        items=list(vec.items())
        for x in range(len(items)):
            for y in range(x,len(items)):
                i,a=items[x]; j,b=items[y]
                add(i,j,cc*a*b*(1 if x==y else 2))
        add(u,u,-cc)
# symmetric matrix: M_ii = Q_ii, M_ij = Q_ij/2 ; scale to integers
den=1
import math
for v in Q.values():
    v=F(v); den=den*v.denominator//math.gcd(den,v.denominator)
den*=2
D=N+1
M=[[0]*D for _ in range(D)]
for (i,j),v in Q.items():
    v=F(v)*den
    if i==j: assert v.denominator==1; M[i][i]+=int(v)
    else:
        h=v/2; assert h.denominator==1; M[i][j]+=int(h); M[j][i]+=int(h)
print("n=%d dim=%d den=%d"%(n,D,den))
Mf=np.array([[float(x) for x in row] for row in M])
ev=np.linalg.eigvalsh(Mf); print("float eig min %.4e max %.4e ratio %.2e"%(ev[0],ev[-1],ev[0]/ev[-1]))
# rigorous: S*M = L L^T + E
diag=np.sqrt(np.diag(Mf)); Dn=np.diag(1/diag)
Mn=Dn@Mf@Dn
delta=ev[0]/ev[-1]*0.5 if ev[0]>0 else 0
Lf=np.linalg.cholesky(Mn-0.5*np.linalg.eigvalsh(Mn)[0]*np.eye(D))
# L for M: M ≈ (Dn^-1 Lf)(...)^T ; scale by 2^K and round to integers
K=40
Li=[[int(round(x)) for x in row] for row in (np.diag(diag)@Lf)*2**K]
S=2**(2*K)
Lo=np.array(Li,dtype=object)
LLt=Lo.dot(Lo.T)
E=np.array(M,dtype=object)*S-LLt
ok=True; worst=None
for i in range(D):
    off=sum(abs(E[i][j]) for j in range(D) if j!=i)
    if not (E[i][i]>off): ok=False
    r=F(int(E[i][i]-off),int(E[i][i])) if E[i][i]!=0 else None
    worst=r if worst is None or (r is not None and r<worst) else worst
print("residual strictly diagonally dominant:",ok," min slack fraction %.3e"%float(worst))
Uv=F(U); Wv=F(W)
print("U/W = %.12f ; U < (b*+1)W :"%float(Uv/Wv), Uv<(bstar+1)*Wv, " => Q <= %d"%bstar if ok and Uv<(bstar+1)*Wv else "")
# Sanity: evaluate B at the witness grid; must satisfy 0 < B(y) <= U - W*Q(witness)
G=[ln.strip() for ln in open('../certificates/%d.grid'%n) if ln.strip()]
yv=[2*int(ch)-1 for r in G for ch in r]+[1]
val=sum(F(v)*yv[i]*yv[j] for (i,j),v in Q.items())/10**14
Wf=F(W,10**14); Uf=F(U,10**14)
qw=int(sys.argv[3])
print("B(witness)=%.6f  U-W*Q=%.6f  consistent=%s"%(float(val),float(Uf-Wf*qw),0<val<=Uf-Wf*qw))

import numpy as np, num
N,L,W=32,8,16; B,k,inr=num.setup(N,L,W,32,np.ones(W))
found=0; rng=np.random.default_rng(201)
for i in range(1500):
    x=rng.normal(size=N)+1j*rng.normal(size=N)
    r=num.solve(x,B,inr)
    if r[0]>1e-5: found=1;break
print('N=32 index',i,'float margin',r[0])
# recompute H
import types
q=2**50
def sol_H(x):
    # reuse by monkeypatching eigvalsh capture
    cap=[]; o=np.linalg.eigvalsh
    np.linalg.eigvalsh=lambda A:(cap.append(A),o(A))[1]
    num.solve(x,B,inr); np.linalg.eigvalsh=o
    xn=x/np.linalg.norm(x); return xn,cap[-2]-np.outer(xn,xn.conj())
xn,H=sol_H(x)
g=lambda z:(int(round(z.real*q)),int(round(z.imag*q)))
xs=[g(z) for z in xn]                       # x = xs/q
HH={(a,b):list(g(H[a,b])) for a in range(N) for b in range(a,N)}   # H = HH/q
for a in range(N): HH[a,a][1]=0
J=[[n for n in range(N) if 0<=r*L-n<W] for r in range(6)]
for d in range(1,W):
    for r in range(5,-1,-1):
        p=[(a,a+d) for a in J[r] if a+d in J[r]]
        if p:
            for z in (0,1): HH[p[0]][z]-=sum(HH[t][z] for t in p)
for G in [[0],range(1,9),range(9,17),range(17,25),range(25,32)]:
    HH[G[0],G[0]][0]-=sum(HH[a,a][0] for a in G)
assert all(sum(HH[a,a+d][z] for a in J[r] if a+d in J[r])==0 for r in range(6) for d in range(W) for z in (0,1))
# exact PD of q^2(xx*+H) as real 64x64 integer matrix, Bareiss
def ent(a,b):
    (p,s),(u,v)=xs[a],xs[b]; re_,im=p*u+s*v,s*u-p*v
    h=HH[min(a,b),max(a,b)]; return re_+q*h[0], im+q*(h[1] if a<=b else -h[1])
E=[[ent(a,b) for b in range(N)] for a in range(N)]
A=[[E[a][b][0] for b in range(N)]+[-E[a][b][1] for b in range(N)] for a in range(N)]+[[E[a][b][1] for b in range(N)]+[E[a][b][0] for b in range(N)] for a in range(N)]
assert all(A[a][b]==A[b][a] for a in range(64) for b in range(64))
prev=1;ok=True
for k in range(64):
    ok&=A[k][k]>0
    for a in range(k+1,64):
        for b in range(k+1,64): A[a][b]=(A[a][b]*A[k][k]-A[a][k]*A[k][b])//prev
    prev=A[k][k]
print('exact: kernel sums zero, xx*+H positive definite:',ok,'nonzero x:',all(any(z) for z in xs),'H!=0',any(any(v) for v in HH.values()))

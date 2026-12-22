"""Independent rigorous verification with ball arithmetic (python-flint / Arb), referee code.
Formulation unrelated to check.py: 8 Cartesian unit vectors, multipliers, no symmetry imposed.
 unknown (v,lambda,w,alpha); F=0 forces alpha=0 because H,Z,|v|^2 are rotation invariant and sum|J3 v|^2>0.
Krawczyk box for a whole parameter cell with a linear predictor; the inertia of the Hessian of H-wZ on
ker(d|v|^2,dZ,gauge) [dim 14] and on ker(d|v|^2,dJ,gauge) [dim 12] is read from interval LDL^T pivots."""
import sys
from flint import arb,arb_mat,ctx
import numpy as np, mpmath as mp
import numerics as Q
N=8; ctx.prec=160; mp.mp.dps=60
def A(x): return arb(mp.nstr(x,50)) if isinstance(x,mp.mpf) else arb(x)
def mid(M): return arb_mat(M.nrows(),M.ncols(),[x.mid() for x in M.entries()])
def ball(r): return arb(0,r)
def sysarb(X,mu,ref):
    v=[[X[3*i+k] for k in range(3)] for i in range(N)]; lam=X[24:32]; w=X[32]; al=X[33]
    F=[arb(0)]*34; J=[[arb(0)]*34 for _ in range(34)]
    for i in range(N):
        for k in range(3):
            F[3*i+k]=-lam[i]*v[i][k]-(w if k==2 else 0); J[3*i+k][24+i]=-v[i][k]
        D=[[arb(0)]*3 for _ in range(3)]
        J[3*i+2][32]=arb(-1); rot=[-v[i][1],v[i][0],arb(0)]
        for k in range(3): F[3*i+k]+=al*rot[k]; J[3*i+k][33]=rot[k]
        for j in range(N):
            if i==j: continue
            d2=1-(v[i][0]*v[j][0]+v[i][1]*v[j][1]+v[i][2]*v[j][2]); assert d2>0
            u=1/d2; u2=u*u
            for k in range(3):
                F[3*i+k]+=u*v[j][k]/2
                for l in range(3):
                    D[k][l]+=u2*v[j][k]*v[j][l]/2
                    J[3*i+k][3*j+l]=((u if k==l else 0)+u2*v[j][k]*v[i][l])/2
        for k in range(3):
            for l in range(3): J[3*i+k][3*i+l]=D[k][l]-(lam[i] if k==l else 0)
        J[3*i][3*i+1]-=al; J[3*i+1][3*i]+=al
        F[24+i]=(v[i][0]**2+v[i][1]**2+v[i][2]**2-1)/2
        for k in range(3): J[24+i][3*i+k]=v[i][k]
        F[32]+=v[i][2]; J[32][3*i+2]=arb(1)
        F[33]+=-ref[i][1]*(v[i][0]-ref[i][0])+ref[i][0]*(v[i][1]-ref[i][1])
        J[33][3*i]=-ref[i][1]; J[33][3*i+1]=ref[i][0]
    F[32]-=mu
    return F,J
def bordered(Y,sig,ref,i1,i2):
    F,J=sysarb(Y[:34],Y[34],ref); J=[r+[arb(0)] for r in J]; J[32][34]=arb(-1)
    r=[arb(0)]*35; r[3*i2+2]=arb(1); r[3*i1+2]=arb(-1); J.append(r); F.append(Y[3*i2+2]-Y[3*i1+2]-sig); return F,J
def col(v): return arb_mat(len(v),1,list(v))
def cell(fun,X0,T,h,r):
    """fun(X,p): p parameter value; X0 mid (exact) at p0. returns (enclosing box for all |p-p0|<=h, radius, slope box) or None."""
    n=len(X0); p0,h=arb(p0_:=T[1]),arb(h); T=T[0]
    F,_=fun(X0,p0); _,Jm=fun(X0,p0); C=mid(arb_mat(Jm)).inv() ; C=mid(C)
    H=[X0[i]+T[i]*ball(h) for i in range(n)]
    P=p0+ball(h)
    try: _,Jh=fun(H,P)
    except AssertionError: return None
    e=[arb(0)]*n; e[-1 if n==35 else 32]=arb(-1)      # dF/dparameter
    a=(C*col(F)).entries(); b=(C*(arb_mat(Jh)*col(T)+col(e))).entries()
    Y=max([(abs(x)+h*abs(y)).upper() for x,y in zip(a,b)],key=float)
    if r is None: r=(2*Y+arb('1e-40')).upper()
    box=[H[i]+ball(r) for i in range(n)]
    try: _,Jb=fun(box,P)
    except AssertionError: return None
    E=C*arb_mat(Jb); 
    for i in range(n): E[i,i]-=1
    Z=max([sum((abs(E[i,j]) for j in range(n)),arb(0)).upper() for i in range(n)],key=float)
    if not (Z<1 and Y+Z*arb(r)<arb(r)): return None
    rad=(Y/(1-Z)).upper()
    tight=[H[i]+ball(rad) for i in range(n)]
    Ce=C*col([-x for x in e]); m=max([abs(x).upper() for x in Ce.entries()],key=float); s=(m*Z/(1-Z)).upper()
    slope=[x+ball(s) for x in Ce.entries()]      # dX/dparameter on the cell
    return tight,rad,slope,r
def inertia(box,full):
    """signs of LDL pivots; None if undecided"""
    X=box[:34]; ref=[[X[3*i+k].mid() for k in range(3)] for i in range(N)]
    _,J=sysarb(X[:33]+[arb(0)],arb(0),ref)
    K=arb_mat([r[:24] for r in J[:24]]); K=(K+K.transpose())/2 # symmetric analytically; intersection-free symmetrisation
    rows=[]
    for i in range(N):
        r=[arb(0)]*24
        for k in range(3): r[3*i+k]=X[3*i+k]
        rows.append(r)
    for c in ([2] if not full else [0,1,2]): rows.append([arb(int(k==c)) for i in range(N) for k in range(3)])
    rows.append([x for i in range(N) for x in (-ref[i][1],ref[i][0],arb(0))])
    G=arb_mat(rows); nG=len(rows); f=lambda M:np.array([float(x.mid()) for x in M.entries()]).reshape(M.nrows(),M.ncols())
    _,_,vt=np.linalg.svd(f(G)); B=vt[nG:].T; ev,U=np.linalg.eigh(B.T@f(K)@B); B=B@U; m=B.shape[1]
    B0=arb_mat([[arb(float(x)) for x in r] for r in B])
    GG=G*G.transpose(); B1=B0-G.transpose()*(GG.inv()*(G*B0))
    M=B1.transpose()*K*B1; S=[[M[i,j] for j in range(m)] for i in range(m)]; order=sorted(range(m),key=lambda i:-abs(ev[i])); neg=0
    for a,i in enumerate(order):
        p=S[i][i]
        if p>0: pass
        elif p<0: neg+=1
        else: return None
        for j in order[a+1:]:
            q=S[j][i]/p
            for l in order[a+1:]: S[j][l]-=q*S[i][l]
    return neg
def rotate_to_mirror(X,i0):
    """rotate about z so that vortex i0 has azimuth 0"""
    c,s=X[3*i0],X[3*i0+1]; r=mp.sqrt(c*c+s*s); c/=r;s/=r; Y=X.copy()
    for i in range(N): Y[3*i],Y[3*i+1]=c*X[3*i]+s*X[3*i+1],c*X[3*i+1]-s*X[3*i]
    return Y
def approx(X): return [A(x) for x in X]

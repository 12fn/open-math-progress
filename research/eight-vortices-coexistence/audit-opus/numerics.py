"""Independent numerics (referee). Cartesian unit vectors + Lagrange multipliers; no
symmetry imposed, nothing imported from or seeded by the author's files."""
import numpy as np, mpmath as mp
from scipy.optimize import minimize
N=8; mp.mp.dps=60

def sph(q): 
    th,ph=q[:N],q[N:]
    return np.c_[np.sin(th)*np.cos(ph),np.sin(th)*np.sin(ph),np.cos(th)]
def H(v):
    return -.5*sum(np.log(1-v[i]@v[j]) for i in range(N) for j in range(i))
def minima(mu,starts=60,seed=1):
    rng=np.random.default_rng(seed); out=[]
    for _ in range(starts):
        v=rng.normal(size=(N,3)); v/=np.linalg.norm(v,axis=1)[:,None]
        q0=np.r_[np.arccos(v[:,2]),np.arctan2(v[:,1],v[:,0])]
        r=minimize(lambda q:H(sph(q)),q0,constraints={'type':'eq','fun':lambda q:np.cos(q[:N]).sum()-mu},method='SLSQP',options=dict(ftol=1e-14,maxiter=800))
        if r.success: out.append((r.fun,sph(r.x)))
    return sorted(out,key=lambda z:z[0])

# Newton in Cartesian variables: unknown (v_i, lambda_i, w, alpha) = 24+8+1+1 = 34
def system(X,mu,ref,E=mp):
    v=[[X[3*i+k] for k in range(3)] for i in range(N)]; lam=X[24:32]; w=X[32]; al=X[33]
    F=mp.matrix(34,1); J=mp.matrix(34,34)
    for i in range(N):
        for k in range(3):
            F[3*i+k]=-lam[i]*v[i][k]-(w if k==2 else 0)
            J[3*i+k,3*i+k]-=lam[i]; J[3*i+k,24+i]=-v[i][k]
        J[3*i+2,32]=-1
        rot=[-v[i][1],v[i][0],0]
        for k in range(3): F[3*i+k]+=al*rot[k]; J[3*i+k,33]=rot[k]
        J[3*i,3*i+1]-=al; J[3*i+1,3*i]+=al
        for j in range(N):
            if i==j: continue
            u=1/(1-sum(v[i][k]*v[j][k] for k in range(3)))
            for k in range(3):
                F[3*i+k]+=u*v[j][k]/2
                for l in range(3):
                    J[3*i+k,3*i+l]+=u*u*v[j][k]*v[j][l]/2
                    J[3*i+k,3*j+l]+=((u if k==l else 0)+u*u*v[j][k]*v[i][l])/2
        F[24+i]=(sum(c*c for c in v[i])-1)/2
        for k in range(3): J[24+i,3*i+k]=v[i][k]
    F[32]=sum(v[i][2] for i in range(N))-mu
    for i in range(N): J[32,3*i+2]=1
    # gauge: <v-ref, J3 ref>=0
    for i in range(N):
        a=[-ref[i][1],ref[i][0]]
        for k in range(2): F[33]+=a[k]*(v[i][k]-ref[i][k]); J[33,3*i+k]=a[k]
    return F,J
def newton(X,mu,ref,it=60,tol=mp.mpf(10)**-34):
    for n in range(it):
        F,J=system(X,mu,ref); d=mp.lu_solve(J,F); X=X-d
        if mp.norm(d,mp.inf)<tol: return X
    raise RuntimeError(('no conv',mp.norm(d,mp.inf)))
def seed(v,mu):
    G=np.zeros((N,3))
    for i in range(N):
        for j in range(N):
            if i!=j: G[i]+=.5*v[j]/(1-v[i]@v[j])
    # least squares lam,w
    A=np.zeros((24,9)); b=G.ravel()
    for i in range(N): A[3*i:3*i+3,i]=v[i]; A[3*i+2,8]=1
    s=np.linalg.lstsq(A,b,rcond=None)[0]
    return mp.matrix(list(v.ravel())+list(s)+[0])
def config(X): return np.array([[float(X[3*i+k]) for k in range(3)] for i in range(N)])
def Hmp(X): 
    return -sum(mp.log(1-sum(X[3*i+k]*X[3*j+k] for k in range(3))) for i in range(N) for j in range(i))/2
def spectra(X,ref=None):
    """(eigs of Hess on ker dZ mod rot [14], on ker dJ mod rot [12], linearisation eigenvalues)"""
    v=config(X); _,J=system(X,sum(X[3*i+2] for i in range(N)),v.tolist())
    HH=np.array(J[:24,:24].tolist(),dtype=float); al=float(X[33])
    T=np.zeros((24,16))
    for i in range(N):
        a=np.cross(v[i],[1,.3,.2]);a/=np.linalg.norm(a);b=np.cross(v[i],a)
        T[3*i:3*i+3,2*i]=a;T[3*i:3*i+3,2*i+1]=b
    K=T.T@HH@T; rot=T.T@np.cross([0,0,1],v).ravel(); dJ=np.array([[1.*(k==l) for _ in range(N) for l in range(3)] for k in range(3)])@T
    def on(C):
        u,s,vt=np.linalg.svd(np.vstack([C,rot])); B=vt[len(C)+1:].T; return np.linalg.eigvalsh(B.T@K@B)
    # linearisation in the rotating frame: xi' = -v x K xi
    Om=np.zeros((16,16))
    for i in range(N):
        t=T[3*i:3*i+3,2*i:2*i+2]
        Om[2*i:2*i+2,2*i:2*i+2]=t.T@np.array([np.cross(-v[i],t[:,k]) for k in range(2)]).T
    return on(dJ[2:]),on(dJ),np.linalg.eigvals(Om@K)
def invariants(X):
    v=config(X); return np.round(np.sort(v[:,2]),6)
if __name__=='__main__':
    mu=3.12; m=minima(mu)
    seen=[]
    for e,v in m:
        if any(abs(e-f)<1e-7 for f,_,_ in seen): 
            for s in seen: s[2][0]+= abs(e-s[0])<1e-7
            continue
        seen.append((e,v,[1]))
    for e,v,c in seen:
        print('\nminimum found',c[0],'times, H=',e)
        try: X=newton(seed(v,mu),mp.mpf('3.12'),v.tolist())
        except Exception as ex: print(ex); continue
        a,b,l=spectra(X)
        print(' w=',mp.nstr(X[32],25),' H=',mp.nstr(Hmp(X),25),' alpha=',mp.nstr(X[33],3))
        print(' |J_xy|=',mp.nstr(sum(X[3*i] for i in range(N)),3),mp.nstr(sum(X[3*i+1] for i in range(N)),3))
        print(' heights',invariants(X)); v=config(X)
        print(' axial radii',np.round(np.sort(np.hypot(v[:,0],v[:,1])),6))
        half=v*[-1,-1,1]; print(' distance to its half-turn image',max(min(np.linalg.norm(p-q) for q in v) for p in half))
        print(' Hess eig on dZ=0 slice (14):',np.round(a,6)); print(' Hess eig on dJ=0 slice (12):',np.round(b,6))
        print(' max Re lin. eig',max(l.real),' imag parts',np.round(np.sort(l.imag[l.imag>1e-5]),5))

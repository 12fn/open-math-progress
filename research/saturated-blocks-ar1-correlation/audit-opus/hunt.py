"""(a) random subadditive correlations and random general covariances: brute-force min E versus min_s L_s and equality rule, b=3;
(b) hunt for L_s < L_centre for nonincreasing nonnegative PD Toeplitz (full Jin-Morgan class)."""
import numpy as np, sys, time
from scipy.linalg import toeplitz
from brute import partitions
rng=np.random.default_rng(1)
def Ls(R):
    k=len(R);o=[]
    for s in range(k):
        i=[t for t in range(k) if t!=s]
        G=R[np.ix_(i,i)]-R[i,s][:,None]-R[s,i][None,:]+R[s,s]; o.append(np.linalg.eigvalsh(G)[-1])
    return np.array(o)
def layouts(b,k):
    n=b*k;v=b*(k-1)+1;L=np.kron(np.eye(b),np.ones((k,1)));P=np.eye(n)-L@L.T/k;out=[]
    A=np.array(list(partitions(n,v)))
    for c in range(0,len(A),4000):
        X=(A[c:c+4000,:,None]==np.arange(v)).astype(float); ok=np.linalg.eigvalsh(X.transpose(0,2,1)@P@X)[:,1]>1e-9
        out.append(A[c:c+4000][ok])
    return np.concatenate(out)
def Evals(A,b,k,R):
    n=b*k;v=b*(k-1)+1;L=np.kron(np.eye(b),np.ones((k,1)));Vi=np.kron(np.eye(b),np.linalg.inv(R));W=Vi-Vi@L@np.linalg.solve(L.T@Vi@L,L.T@Vi)
    X=(A[:,:,None]==np.arange(v)).astype(float);return 1/np.linalg.eigvalsh(X.transpose(0,2,1)@W@X)[:,1]
def starpos(a,b,k):
    c=np.bincount(a);m=np.flatnonzero(c>1)
    if len(m)!=1: return None
    p=np.flatnonzero(a==m[0]);
    return tuple(p%k) if len(p)==b and list(p//k)==list(range(b)) else None
def subadd(rho):
    k=len(rho);d=1-rho
    return all(d[a+b]<=d[a]+d[b]+1e-12 for a in range(k) for b in range(k-a))
if __name__=='__main__':
    b=3
    for k in (3,4,5,6):
        A=layouts(b,k);S=[starpos(a,b,k) for a in A];cnt=bad=eqbad=0;t0=time.time()
        while cnt<(60 if k<6 else 25):
            rho=np.r_[1,np.sort(rng.random(k-1)*rng.choice([.3,1]))[::-1]]
            if rng.random()<.3: rho[rng.integers(1,k):]=rho[-1]     # flats
            R=toeplitz(rho)
            if not subadd(rho) or np.linalg.eigvalsh(R)[0]<1e-6: continue
            cnt+=1;e=Evals(A,b,k,R);L=Ls(R);m=L.min();cs={(k-1)//2,k//2}
            if abs(e.min()-m)>1e-8 or L[(k-1)//2]>m+1e-9: bad+=1
            mins={s for s in range(k) if L[s]<m+1e-9}
            pred=np.array([s is not None and set(s)<=mins for s in S])
            if not np.array_equal(pred,e<m+1e-9): eqbad+=1
        cg=bg=0
        while cg<25:
            G=rng.normal(size=(k,k+rng.integers(0,3)));R=G@G.T+.01*np.eye(k);cg+=1
            if abs(Evals(A,b,k,R).min()-Ls(R).min())>1e-7*Ls(R).min(): bg+=1
        print(f"k={k}: subadditive {cnt} trials, bad optimum {bad}, bad equality set {eqbad}; general covariance {cg} trials, minimax mismatches {bg}; {time.time()-t0:.0f}s",flush=True)

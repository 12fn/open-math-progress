"""Optimal value with raw integer draws AND the total announced (upper game for sections 8-13), any maximiser wins.
Exact Bellman recursion on (current max x, remaining sum y) up to a cap; everything over the cap is reported as dropped mass.
X = floor(scale*Pareto(beta)), so relative atoms are about beta/scale/(size)."""
import numpy as np, sys, scipy.fft as sf
beta=sys.argv[1];scale=int(sys.argv[2]);N=int(sys.argv[3]);nmax=int(sys.argv[4]);report=set(map(int,sys.argv[5].split(',')))
u=np.arange(N+1,dtype=float)
surv=(lambda k:np.exp(-k/scale)) if beta=='exp' else (lambda k:np.clip(1-(k-1)/scale,0,1))
f=surv(u)-surv(u+1); f[0]=0; f/=f.sum()
L=sf.next_fast_len(2*N+2,real=True)
xs=np.arange(N+1)
A=np.zeros((N+1,N+1)); A[:,0]=1.0      # m=0
C=np.zeros((N+1,N+1))
def step(A,C):
    M=np.maximum(A,C)
    nA=np.empty_like(A);nC=np.empty_like(C)
    B=np.zeros_like(C)
    for x in range(1,N+1): B[x,x:]=f[x]*M[x,:N+1-x]
    del M
    B=np.cumsum(B[::-1],axis=0)[::-1]
    for s in range(0,N+1,250):
        r=xs[s:s+250]
        G=np.where(u[None,:]<=r[:,None],f,0.0); FA=sf.rfft(G,L,axis=1,workers=2)
        nA[s:s+250]=np.maximum(sf.irfft(FA*sf.rfft(A[s:s+250],L,axis=1,workers=2),L,axis=1,workers=2)[:,:N+1],0)
        G[np.arange(len(r)),r]=0; FC=sf.rfft(G,L,axis=1,workers=2)
        nC[s:s+250]=np.maximum(sf.irfft(FC*sf.rfft(C[s:s+250],L,axis=1,workers=2),L,axis=1,workers=2)[:,:N+1],0)
    nC+=B
    return nA,nC
fs=np.array([1.0]+[0]*N)  # law of rest sum
for m in range(1,nmax):
    A,C=step(A,C)
    fs=np.maximum(sf.irfft(sf.rfft(fs,L)*sf.rfft(f,L),L)[:N+1],0)
    n=m+1
    if n in report:
        p=(f*np.maximum(A,C).sum(1)).sum(); drop=1-f.sum()*fs.sum()
        print(f"beta={beta} scale={scale} n={n}: value in [{p:.5f},{p+drop:.5f}] dropped={drop:.5f}  ratio(value|kept)={p/(1-drop):.5f}  vs v_n~{.580164+.2775/n:.5f}",flush=True)

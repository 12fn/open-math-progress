# Independent numerics for M_N of complete k-uniform hypergraph states.
# Amplitudes 2^{-N/2} s(|x|), s(t)=(-1)^{C(t,k)}. Built directly from binomials, no use of the proof's formulas.
import sys, math, random
import mpmath as mp
import numpy as np
from math import comb

def sgn(t,k): return -1 if comb(t,k)%2 else 1

def sym_overlap_np(N,k,X1,X2):
    # overlap of symmetric bra (x1,x2)^{⊗N} with H_N: 2^{-N/2} sum_t C(N,t) s(t) x1^{N-t} x2^t  (direct, no Fourier)
    tot=0
    for t in range(N+1):
        tot=tot+comb(N,t)*sgn(t,k)*X1**(N-t)*X2**t
    return tot/2**(N/2)

def sym_overlap_mp(N,k,a,b):
    x1=mp.cos(a); x2=mp.sin(a)*mp.expj(b)
    tot=mp.mpc(0)
    for t in range(N+1):
        tot+=comb(N,t)*sgn(t,k)*x1**(N-t)*x2**t
    return abs(tot)/mp.sqrt(mp.mpf(2)**N)

def sym_max(N,k,grid=400,dps=60):
    A=np.linspace(0,np.pi/2,grid); B=np.linspace(0,2*np.pi,2*grid,endpoint=False)
    AA,BB=np.meshgrid(A,B,indexing='ij')
    V=np.abs(sym_overlap_np(N,k,np.cos(AA).astype(complex),np.sin(AA)*np.exp(1j*BB)))
    # local maxima candidates (periodic in b)
    cands=[]
    for i in range(1,grid-1):
        for j in range(2*grid):
            v=V[i,j]
            nb=[V[i+di,(j+dj)%(2*grid)] for di in (-1,0,1) for dj in (-1,0,1) if di or dj]
            if v>=max(nb): cands.append((v,A[i],B[j]))
    # also edges a=0,a=pi/2
    cands.append((V[0,0],0.0,0.0)); cands.append((V[-1].max(),np.pi/2,B[V[-1].argmax()]))
    cands.sort(reverse=True)
    vmax=cands[0][0]
    cands=[c for c in cands if c[0]>vmax*0.9][:8]
    mp.mp.dps=dps
    best=mp.mpf(0); arg=None
    for v,a,b in cands:
        f=lambda a_,b_: -mp.log(sym_overlap_mp(N,k,a_,b_))
        x=mp.matrix([mp.mpf(a),mp.mpf(b)])
        for it in range(60):
            g=mp.matrix([mp.diff(lambda s: f(s,x[1]),x[0]), mp.diff(lambda s: f(x[0],s),x[1])])
            H=mp.matrix(2,2)
            H[0,0]=mp.diff(lambda s: f(s,x[1]),x[0],2); H[1,1]=mp.diff(lambda s: f(x[0],s),x[1],2)
            H[0,1]=H[1,0]=mp.diff(f,(x[0],x[1]),(1,1))
            try: step=mp.lu_solve(H,g)
            except ZeroDivisionError: break
            # damped
            fx=f(x[0],x[1]); lam=1
            while lam>1e-6:
                y=x-lam*step
                if f(y[0],y[1])<=fx: break
                lam/=2
            x=y
            if mp.norm(step)<mp.mpf(10)**(-dps//2+5): break
        val=sym_overlap_mp(N,k,x[0],x[1])
        if val>best: best=val; arg=(x[0],x[1])
    return best,arg

def general_max_ALS(N,k,starts=30,iters=400,seed=0):
    # unrestricted product bras, via Fourier-free representation: overlap = sum_x s(|x|)/2^{N/2} prod phi_n(x_n)
    # use transfer over Hamming weight: dp over sites tracking weight (exact, O(N^2))
    rng=np.random.default_rng(seed)
    s=np.array([sgn(t,k) for t in range(N+1)],float)
    best=0
    for st in range(starts):
        phi=rng.normal(size=(N,2))+1j*rng.normal(size=(N,2)); phi/=np.linalg.norm(phi,axis=1,keepdims=True)
        last=0
        for it in range(iters):
            for n in range(N):
                # polynomial in weight: prod_{m!=n} (phi_m0 + phi_m1 X)
                poly=np.array([1+0j])
                for m in range(N):
                    if m!=n: poly=np.convolve(poly,[phi[m,0],phi[m,1]])
                v0=np.dot(poly,s[:N]); v1=np.dot(poly,s[1:N+1])
                v=np.array([v0,v1]); phi[n]=np.conj(v)/np.linalg.norm(v)
            poly=np.array([1+0j])
            for m in range(N): poly=np.convolve(poly,[phi[m,0],phi[m,1]])
            val=abs(np.dot(poly,s))/2**(N/2)
            if abs(val-last)<1e-15: break
            last=val
        best=max(best,val)
    return best

def general_max_ALS2(N,k,starts=16,maxsweeps=3000,seed=0,tol=1e-15):
    rng=np.random.default_rng(seed)
    s=np.array([sgn(t,k) for t in range(N+1)],float)
    best=0
    def full(phi):
        poly=np.array([1+0j])
        for m in range(N): poly=np.convolve(poly,phi[m])
        return abs(np.dot(poly,s))/2**(N/2)
    for st in range(starts):
        phi=rng.normal(size=(N,2))+1j*rng.normal(size=(N,2)); phi/=np.linalg.norm(phi,axis=1,keepdims=True)
        last=-1
        for sw in range(maxsweeps):
            suf=[None]*(N+1); suf[N]=np.array([1+0j])
            for m in range(N-1,-1,-1): suf[m]=np.convolve(suf[m+1],phi[m])
            pre=np.array([1+0j])
            for n in range(N):
                poly=np.convolve(pre,suf[n+1])
                v=np.array([np.dot(poly,s[:N]),np.dot(poly,s[1:N+1])])
                phi[n]=np.conj(v)/np.linalg.norm(v)
                pre=np.convolve(pre,phi[n])
            val=abs(np.dot(pre,s))/2**(N/2)
            if abs(val-last)<tol: break
            last=val
        best=max(best,val)
    return best

def rule(k,N):
    D=1<<k.bit_length(); h=D//2; th=mp.pi/D
    if k==2: return mp.mpf(1)/mp.sqrt(2),None,None,None
    if k==h:
        C=2/(D*mp.sin(th)); t=mp.cos(2*th); m=mp.sin(th)/mp.sin(3*th)
        v=-C*(1-m)*mp.cos(2*(N+1)*th); g=C*(1-m)*mp.tan(2*th)
    else:
        w=bin(k).count('1'); p=mp.mpf(2)**(1-w); C=1-p
        R=p
        f=1
        while f<=h:
            if not k&f: R*=mp.cos(f*th)
            f*=2
        t=mp.cos(th); g=2*R*mp.tan(th); v=2*R*mp.cos((N-k+1)*th)
        if k==h+1: v=abs(v)
    if abs(v)>mp.mpf(10)**(-mp.mp.dps+10):
        return C,v*t**N,0,v
    return C,g**2/(2*C)*N*t**(2*N),1,g**2/(2*C)

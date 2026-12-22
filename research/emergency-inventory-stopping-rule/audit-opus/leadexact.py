"""Rigorous false stop in the exponential-lead-time model (section 4, Table 3), at a parameter set of the paper's Table 10.
Float potentials are rounded to multiples of 2^-30; every residual is then computed in exact integers.
Least residual over all actions <= cost of every policy with that (s,S); largest residual under one fixed policy >= its cost.
Constant continuation above level L, as in proof.md. usage: leadexact.py mu nu K  s1 K s2 S2  s1 S1 s2 S2
(K: claimed stop; then the best policy there; then the cheaper policy, s2=S2=s1 meaning no emergency orders)"""
import sys, numpy as np
from fractions import Fraction as Q
def solve(A,c,n,S,quad):
    """zero of the potential at N_S, or at another level if that is badly conditioned; quad = Gaussian elimination in long double"""
    best=None
    for k in ((S,) if quad else (S,0,S//2)):
        A[2*n]=0; A[2*n,n+k]=1
        if quad:
            M=np.column_stack([A,-c]).astype(np.longdouble); m=len(M)
            for q in range(m):
                r=q+int(abs(M[q:,q]).argmax()); M[[q,r]]=M[[r,q]]; R=np.flatnonzero(M[q+1:,q])+q+1
                C=np.flatnonzero(M[q,q:])+q; M[np.ix_(R,C)]-=np.outer(M[R,q]/M[q,q],M[q,C]); M[q+1:,q]=0
            x=np.zeros(m,np.longdouble)
            for q in range(m-1,-1,-1): x[q]=(M[q,-1]-M[q,q+1:m]@x[q+1:])/M[q,q]
            return x
        x=np.linalg.solve(A,-c); m=abs(x).max()
        if best is None or m<best[0]: best=(m,x)
        if m<1e6: break
    return best[1]
def potentials(p,l,s,S,L,em=None,quad=False):
    lam,mu,nu,h,b,Ko,Ke,co,ce=map(float,p); l=float(l); n=L+1; lev=np.arange(n); I=lev; free=em is None; em=lev.copy() if free else em
    for it in range(60):
        A=np.zeros((2*n+1,2*n+1)); c=np.zeros(2*n+1); J=I[:s+1]
        A[I,I]-=nu; A[I,n+I]+=nu; A[I[1:],I[1:]]-=lam; A[I[1:],I[:-1]]+=lam; c[:n]=h*lev; c[0]+=lam*b
        A[n+I,n+I]-=mu; A[n+I,em]+=mu; A[n+I[1:],n+I[1:]]-=lam; A[n+I[1:],n+I[:-1]]+=lam; c[n:2*n]=h*lev+mu*np.where(em>lev,Ke+ce*(em-lev),0); c[n]+=lam*b
        A[n+J,n+J]-=l; A[n+J,n+S-s+J]+=l; c[n+J]+=l*(Ko+co*(S-s)); A[:2*n,2*n]=-1; 
        x=solve(A,c,n,S,quad); F=x[:n]; new=em.copy()
        if not free: break
        for i in range(s+1,n):
            v=F[i:]+np.where(lev[i:]>i,Ke+ce*(lev[i:]-i),0); m=int(v.argmin())
            if v[m]<v[em[i]-i]-1e-9: new[i]=i+m
        if (new==em).all(): break
        em=new
    return x,em
Z=2**30
def toint(v):
    a,b=(v*Z).as_integer_ratio() if hasattr(v,'as_integer_ratio') else (int(v*Z),1); return a//b
def residuals(p,l,s,S,L,x,em=None):
    D=Q(1)
    for a in (*p,l): D=Q(np.lcm(D.numerator,Q(a).denominator))
    D=int(D); lam,mu,nu,h,b,Ko,Ke,co,ce=[int(Q(a)*D) for a in p]; l=int(l*D); n=L+1   # everything scaled by D; charges by D^2
    V=[toint(v) for v in x[:2*n]]; F,N=V[:n],V[n:]; W=D*Z; out=[]           # residual*(D^2 Z)
    for i in range(n):
        d=lambda A:lam*D*(A[i-1]-A[i]) if i else lam*b*Z
        out.append(h*i*W+d(F)+nu*D*(N[i]-F[i]))
        if i<=s: e=F[i]*D
        elif em is None: e=min(F[y]*D+((Ke+ce*(y-i))*Z if y>i else 0) for y in range(i,n))
        else: y=int(em[i]); e=F[y]*D+((Ke+ce*(y-i))*Z if y>i else 0)
        out.append(h*i*W+d(N)+mu*(e-N[i]*D)+(l*(D*(N[i+S-s]-N[i])+(Ko+co*(S-s))*Z) if i<=s else 0))
    out+=[h*(L+1)*W+nu*D*(N[L]-F[L]),h*(L+1)*W+mu*D*(F[L]-N[L])]
    return out,D*D*Z
def low(p,l,s,S,goal):
    """rigorous lower bound; stops trying truncation levels and precisions once it exceeds goal"""
    best=None
    for quad,Ls in ((False,(S+6,S+14,S+25,S+40)),(True,(S+14,S+30,S+50,S+80,S+110))):
        for L in Ls:
            x,em=potentials(p,l,s,S,L,quad=quad); o,w=residuals(p,l,s,S,L,x); v=Q(min(o),w); best=v if best is None or v>best else best
            if best>goal: return best
    return best
def high(p,l,s,S,t,T):
    L=max(S,T); em=np.arange(L+1); em[s+1:t+1]=T; x,_=potentials(p,l,s,S,L,em); o,w=residuals(p,l,s,S,L,x,em); return Q(max(o[:-2]),w)
if __name__=='__main__':
    from multiprocessing import Pool
    mu,nu=Q(sys.argv[1]),Q(sys.argv[2]); K=int(sys.argv[3]); a=tuple(map(int,sys.argv[4:8])); w=tuple(map(int,sys.argv[8:12])); assert a[1]==K
    p=tuple(map(Q,(5,mu,nu,1,100,10,30,5,5))); l=Q(1); U,W=high(p,l,*a),high(p,l,*w); assert W<U
    J=[(p,l,s,S,U if S==K+1 else W) for S in range(1,K+2) for s in range(S)]
    with Pool(8) as P: R=P.starmap(low,J,chunksize=1)
    lo={}
    for (_,_,s,S,_),v in zip(J,R): lo[S]=min(lo.get(S,(v,s)),(v,s))
    print('F(%d) <= %.7f at %s;  F(%d) >= %.7f (s1=%d);  every F(1..%d) >= %.7f;  cost of %s <= %.7f'%(K,U,a,K+1,*lo[K+1],K,min(lo[S][0] for S in range(1,K+1)),w,W))
    print('unproved pairs:',[(s,S,round(float(v),4)) for (_,_,s,S,g),v in zip(J,R) if v<=g][:20])
    assert all(v>g for (*_,g),v in zip(J,R)); print('RIGOROUS PASS: the first S1 with F(S1+1)>=F(S1) is at most %d, and every F(S1) up to there exceeds the cost of %s'%(K,w))

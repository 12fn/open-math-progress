"""Safe stopping bound. For R>=1 let g(R) be the least average cost of the relaxed decision problem in which,
whenever the supplier is on, a regular order may be placed at any stock but only up to a level y>=R, an order is
forced when stock would be 0 in the on mode, and any emergency target is allowed at disruption. Every policy with
S1>=R is feasible there, so g(R)<=F(S) for all S>=R, and g is nondecreasing. Safe rule: stop at the first S with
g(S+1)>=min_{k<=S}F(k).  lower() returns a rigorous rational lower bound for g(R): float potentials are rounded to
rationals and the least residual is computed exactly, with constant continuation above level L."""
import numpy as np, math
from fractions import Fraction as Q
def pi(p,R,L):
    lam,mu,nu,h,b,Ko,Ke,co,ce=map(float,p); n=2*L+1   # F_0..F_L -> 0..L ; N_1..N_L -> L+1..2L
    lev=np.arange(L+1.); N=lambda i:L+i
    rd=[R]*(L+1); rr=[R if i==0 else 0 for i in range(L+1)]; em=list(range(L+1)); g=None
    # rd[i]: target if ordering when a demand hits N_i (0 = do not), rr[i]: same at recovery in F_i, em[i]: target at disruption
    rd=[0,max(R,1)]+[0]*(L-1)
    for it in range(200):
        A=np.zeros((n+1,n+1)); c=np.zeros(n+1)
        for i in range(L+1):
            A[i,i]-=nu+(lam if i else 0); c[i]=h*i+(0 if i else lam*b)
            if i: A[i,i-1]+=lam
            if rr[i]: A[i,N(rr[i])]+=nu; c[i]+=nu*(Ko+co*(rr[i]-i))
            else: A[i,N(i)]+=nu
        for i in range(1,L+1):
            k=N(i); A[k,k]-=lam+mu; c[k]=h*i
            if rd[i]: A[k,N(rd[i])]+=lam; c[k]+=lam*(Ko+co*(rd[i]-i+1))
            else: A[k,N(i-1)]+=lam
            A[k,em[i]]+=mu
            if em[i]>i: c[k]+=mu*(Ke+ce*(em[i]-i))
        A[:n,n]=-1; A[n,N(L)]=1
        x=np.linalg.solve(A,-c); V=x[:n]; g=x[n]; F=V[:L+1]; Nn=np.r_[np.inf,V[L+1:]]
        ch=False
        for i in range(L+1):
            def bo(j,free): # best order from stock j; free = value of not ordering
                lo=max(R,j+1); 
                if lo>L: return 0,free
                cand=Nn[lo:]+Ko+co*(lev[lo:]-j); m=int(cand.argmin()); return (lo+m,cand[m]) if cand[m]<free-1e-10 else (0,free)
            cur=lambda y,j,free:(Nn[y]+Ko+co*(y-j)) if y else free
            y,v=bo(i,Nn[i]) 
            if v<cur(rr[i],i,Nn[i])-1e-9*max(1,abs(v)): rr[i]=y; ch=True
            if i:
                y,v=bo(i-1,Nn[i-1])
                if v<cur(rd[i],i-1,Nn[i-1])-1e-9*max(1,abs(v)): rd[i]=y; ch=True
                cand=F[i:]+np.where(lev[i:]>i,Ke+ce*(lev[i:]-i),0); m=int(cand.argmin())
                if cand[m]<cand[em[i]-i]-1e-9*max(1,abs(cand[m])): em[i]=i+m; ch=True
        if not ch: break
    return g,F,Nn,rd,rr,em
def lower(p,R,L):
    g,F,N,*_=pi(p,R,L); r=lambda x:Q(round(float(x)*2**40),2**40)
    F=[r(x) for x in F]; N=[None]+[r(x) for x in N[1:]]; lam,mu,nu,h,b,Ko,Ke,co,ce=p; B=[]
    order=lambda j:min((N[y]+Ko+co*(y-j) for y in range(max(R,j+1),L+1)),default=None)
    for i in range(L+1):
        o=order(i); opt=[v for v in ([N[i]] if i else [])+[o] if v is not None]
        B.append(h*i+(lam*(F[i-1]-F[i]) if i else lam*b)+nu*(min(opt)-F[i]))
        if i:
            o=order(i-1); opt=[v for v in ([N[i-1]] if i>1 else [])+[o] if v is not None]
            e=min(F[y]+(Ke+ce*(y-i) if y>i else 0) for y in range(i,L+1))
            B.append(h*i+lam*(min(opt)-N[i])+mu*(e-N[i]))
    assert R<=L; B+=[h*(L+1)+nu*(N[L]-F[L]),h*(L+1)+mu*(F[L]-N[L])]
    return min(B)

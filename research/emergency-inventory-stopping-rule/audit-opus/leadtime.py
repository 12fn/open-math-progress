"""Section 4 model (exponential regular lead time, rate l; Table 3 and equations 24-25), NUMERICAL (double precision).
For each (s,S) Howard improvement over all emergency targets; if the result is a threshold rule it is the exact inner optimum
up to rounding. usage: leadtime.py [grid]  (grid = the paper's Table 10 parameters)"""
import numpy as np, sys
def solve(A,c,n,S):
    """zero of the potential at N_0 (with this choice all 35 published costs of Table 10 are reproduced)"""
    best=None
    for k in (0,):
        A[2*n]=0; A[2*n,n+k]=1; x=np.linalg.solve(A,-c); m=abs(x).max()
        if best is None or m<best[0]: best=(m,x)
        if m<1e6: break
    return best[1]
def inner(p,l,s,S,L):
    lam,mu,nu,h,b,Ko,Ke,co,ce=p; n=L+1; lev=np.arange(n); em=lev.copy()
    for it in range(60):
        A=np.zeros((2*n+1,2*n+1)); c=np.zeros(2*n+1); I=np.arange(n)
        A[I,I]-=nu; A[I,n+I]+=nu; A[I[1:],I[1:]]-=lam; A[I[1:],I[:-1]]+=lam; c[:n]=h*lev; c[0]+=lam*b
        A[n+I,n+I]-=mu; A[n+I,em]+=mu; A[n+I[1:],n+I[1:]]-=lam; A[n+I[1:],n+I[:-1]]+=lam; c[n:2*n]=h*lev+mu*np.where(em>lev,Ke+ce*(em-lev),0); c[n]+=lam*b
        J=I[:s+1]; A[n+J,n+J]-=l; A[n+J,n+S-s+J]+=l; c[n+J]+=l*(Ko+co*(S-s))
        A[:2*n,2*n]=-1; 
        x=solve(A,c,n,S); F=x[:n]; new=em.copy()
        for i in range(s+1,n):
            v=F[i:]+np.where(lev[i:]>i,Ke+ce*(lev[i:]-i),0); m=int(v.argmin())
            if v[m]<v[em[i]-i]-1e-9: new[i]=i+m
        if (new==em).all(): break
        em=new
    o=[i for i in range(s+1,n) if em[i]>i]; thr=(not o) or (o==list(range(s+1,max(o)+1)) and len(set(em[o]))==1 and em[o[0]]>=max(o))
    return x[2*n],(max(o),int(em[o[0]])) if o else None,thr
def table(p,l,Smax,L):
    out=[]
    for S in range(1,Smax+1):
        r=[(*inner(p,l,s,S,L),s) for s in range(S)]; g,e,th,s=min(r,key=lambda q:q[0]); out.append((S,g,s,e,all(q[2] for q in r)))
    return out
def report(a):
    name,p,l,Smax,L=a; t=table(p,l,Smax,L); st=next((i for i in range(len(t)-1) if t[i+1][1]>=t[i][1]),len(t)-1); g=min(t,key=lambda q:q[1])
    f=lambda q:f'S1={q[0]} s1={q[2]} (s2,S2)={q[3]} cost {q[1]:.4f}'
    return f'{name} l={l}: first stop {f(t[st])} | least for S1<={Smax}: {f(g)} | loss {100*(t[st][1]/g[1]-1):.4f}% | inner optima all threshold rules: {all(q[4] for q in t)}'
if __name__=='__main__':
    from multiprocessing import Pool
    if 'grid' in sys.argv:
        J=[(f'Table 10 1/nu={m} mu/nu={r}',(5,r/m,1/m,1,100,10,30,5,5),1,72,125 if m==10 else 90) for m in (10,1,.5,.25,.1) for r in (1,.8,.5,.25,.1,.05,.01)]
    else:
        J=[(n,p,l,S,L) for n,p,S,L in [('Table 7 (Ke/Ko=3, mu/nu=.5)',(5,.5,1,1,100,10,30,5,5),45,60),('Table 7 (Ke/Ko=5, mu/nu=1)',(5,1,1,1,100,10,50,5,5),50,65),('claimed',(1,.1,.1,1,50,4,29,1,8),36,45)] for l in (1000,50,10,5,2)]
    with Pool(10) as P:
        for x in P.imap(report,J): print(x,flush=True)

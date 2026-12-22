# IESA straight from eqs (1),(6)-(10) for general k, Erlang B by recursion; true model by CTMC.
from mpmath import mp, mpf, binomial, sqrt, pi, quad, exp, inf, erfc
mp.dps=50
def E(N,A):
    b=mpf(1)
    for j in range(1,N+1): b=A*b/(j+A*b)
    return b
def P(o,n,k,G): return mpf(0) if o<k else binomial(o,k-n)/binomial(G,k-n)
def iesa(G,k,N,lam):
    a={};at={};w={};b={}
    A0=mpf(lam)
    g=lambda d,*key:d.get(key,mpf(0))
    tot=mpf(0)
    for j in range(G):
        for n in range(0,k):
            if n==0: a[j,0]=A0 if j==0 else mpf(0)
            elif n<=j:
                w[j,n]=g(at,j-1,n-1)*b[j-1]-(g(at,j-2,n-1)*b[j-2] if j>1 else 0)
                a[j,n]=w[j,n]*(1-P(j,n,k,G))
            else: continue
            at[j,n]=g(at,j-1,n)+a[j,n]
        A=sum(g(at,j,n) for n in range(0,min(j,k-1)+1)); b[j]=E(N,A)
    v10=1-A*(1-b[G-1])/lam
    return v10,A
def opca(G,N,lam):
    lam=mpf(lam);A=lam
    for j in range(G-1): A=lam+A*E(N,A)
    return 1-A*(1-E(N,A))/lam
def true(G,N,lam): return E(G*N,G*mpf(lam))
if __name__=='__main__':
    worst=0
    for G in range(1,13):
        for N in (1,2,3,7):
            for r in ('.3','.9','1','1.4','3'):
                x=iesa(G,G,N,N*mpf(r))[0];y=opca(G,N,N*mpf(r)); worst=max(worst,abs(x/y-1))
    print('IESA(6)-(10) vs (19,21,22), k=G, worst rel diff',mp.nstr(worst,5))
    # CTMC for true model with random routing
    import numpy as np, itertools
    for G,N,k,lam in [(2,2,2,2.),(3,2,3,2.),(3,2,3,1.1),(3,2,2,2.),(4,1,4,1.)]:
        S=list(itertools.product(range(N+1),repeat=G)); ix={s:i for i,s in enumerate(S)}
        Q=np.zeros((len(S),)*2); loss=np.zeros(len(S))
        for s in S:
            i=ix[s]
            for g in range(G):
                routes=list(itertools.permutations([x for x in range(G) if x!=g],k-1))
                for rt in routes:
                    for t in (g,)+rt:
                        if s[t]<N:
                            q=list(s);q[t]+=1;Q[i,ix[tuple(q)]]+=lam/len(routes);break
                    else: loss[i]+=lam/len(routes)
                if s[g]:
                    q=list(s);q[g]-=1;Q[i,ix[tuple(q)]]+=s[g]
        Q-=np.diag(Q.sum(1));A=np.vstack([Q.T,np.ones(len(S))]);p=np.linalg.lstsq(A,np.r_[np.zeros(len(S)),1],rcond=None)[0]
        print(G,N,k,lam,'CTMC',p@loss/(G*lam),'E(GN,Glam)',float(true(G,N,lam)),'IESA',float(iesa(G,k,N,lam)[0]))

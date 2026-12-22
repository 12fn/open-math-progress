"""Case I on the LABELLED chain (all 2^n states x selected index).  Two independent solvers:
 LP: min g s.t. reward + generator(v) <= g, v(x,u') - c <= v(x,u).  Exact for the CTMDP with impulses.
 RVI: uniformised relative value iteration, with policy extraction."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def lp(n,a,c):
    d=(1-a)/a; S=list(itertools.product((0,1),repeat=n)); ix={(s,u):i for i,(s,u) in enumerate(itertools.product(S,range(n)))}
    N=len(ix); R=[];C=[];V=[];b=[];k=0
    for (s,u),i in ix.items():
        for j in range(n):
            t=list(s);t[j]^=1;q=d if s[j] else 1.
            R+=[k,k];C+=[ix[tuple(t),u],i];V+=[q,-q]
        R.append(k);C.append(N);V.append(-1.);b.append(-s[u]);k+=1
        for w in range(n):
            if w!=u: R+=[k,k];C+=[ix[s,w],i];V+=[1.,-1.];b.append(c);k+=1
    A=coo_matrix((V,(R,C)),shape=(k,N+1)).tocsr(); o=np.zeros(N+1);o[N]=1
    bd=[(None,None)]*(N+1);bd[0]=(0,0)
    r=linprog(o,A_ub=A,b_ub=b,bounds=bd,method='highs',options=dict(primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10)); assert r.status==0,r.message
    return r.fun
def rvi(n,a,c,tol=1e-12):
    d=(1-a)/a; L=n*max(1,d)*1.05; S=np.array(list(itertools.product((0,1),repeat=n))); M=len(S)
    rate=np.where(S==1,d,1.); nb=np.array([[i^(1<<(n-1-j)) for j in range(n)] for i in range(M)])
    v=np.zeros((M,n))
    for it in range(10**6):
        w=S/L+v+((rate[:,:,None]*(v[nb]-v[:,None,:])).sum(1))/L       # wait in (s,u)
        best=np.max(w,axis=1,keepdims=True)-c
        nv=np.maximum(w,best); df=nv-v
        if df.max()-df.min()<tol/L: break
        v=nv-nv[0,0]
    g=L*(df.max()+df.min())/2
    # policy: strictly prefer switch?
    ok=True; tol2=1e-9
    for i in range(M):
        for u in range(n):
            gain=max(w[i,k] for k in range(n) if k!=u)-c-w[i,u]
            claim = (S[i,u]==0 and S[i].max()==1 and c<a)
            if claim and gain< -tol2: ok=False
            if (not claim) and gain>tol2: ok=False
            if abs(c-a)>1e-12 and c>0 and claim and not gain>tol2: ok=False
    return g,ok
if __name__=="__main__":
    worst=0;w2=0;cnt=0;allok=True
    for n in (2,3,4,5):
        for a in (.08,.25,.4,.6,.9):
            for c in (0.,1e-4,.5*a*a,a*a,.5*a,a-1e-3,a,a+1e-3,1.5*a):
                h=min(a,c); F=h+(1-h/a)*(1-(1-a)**n)
                l=lp(n,a,c); g,ok=rvi(n,a,c); worst=max(worst,abs(l-F)); w2=max(w2,abs(g-F)); allok&=ok; cnt+=1
                if not ok or abs(l-F)>1e-7: print("CHECK",n,a,c,l-F,g-F,ok)
    print(cnt,"cases; max |LP-formula|",worst,"; max |RVI-formula|",w2,"; policy always as claimed:",allok)

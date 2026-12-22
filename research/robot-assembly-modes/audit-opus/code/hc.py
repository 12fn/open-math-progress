"""Own homotopy counter: pinned graph, one spoke per site, on (P^1)^v. Start systems are products of linear forms."""
import numpy as np, itertools, sys
def edgeK(Ci,Cj,ri,rj,t):
    # F=(A+x-y)(B x y + ri y - rj x)-t x y ; K[a,b] coefficient x^a y^b
    A=Ci[0]-Cj[0];B=Ci[1]-Cj[1]
    K=np.zeros((3,3),complex)
    lin={(0,0):A,(1,0):1,(0,1):-1}; q={(1,1):B,(0,1):ri,(1,0):-rj}
    for (a,b),u in lin.items():
        for (c,d),w in q.items(): K[a+c,b+d]+=u*w
    K[1,1]-=t
    return K
def mob(rng):
    M=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
    return np.linalg.qr(M)[0]
def T3(M):
    # x=(a w+b)/(c w+d): x^k (homog deg 2) -> rows k: coefficients in w
    a,b,c,d=M.ravel(); X=np.array([b,a]);Y=np.array([d,c])
    return np.array([np.convolve(Y,Y),np.convolve(X,Y),np.convolve(X,X)])
def orientations(v,edges):
    # assignments edge->endpoint, bijective
    out=[]
    def rec(k,used,ch):
        if k==len(edges): out.append(tuple(ch)); return
        for s in (0,1):
            x=edges[k][s]
            if x not in used: rec(k+1,used|{x},ch+[s])
    rec(0,frozenset(),[]); return out
def ev(K,edges,w):
    P=w.shape[0];v=w.shape[1]
    pw=np.stack([np.ones_like(w),w,w*w],-1); dp=np.stack([np.zeros_like(w),np.ones_like(w),2*w],-1)
    F=np.zeros((P,len(edges)),complex);J=np.zeros((P,len(edges),v),complex)
    for k,(i,j) in enumerate(edges):
        Kq=np.einsum('pab,pb->pa',K[:,k],pw[:,j]); 
        F[:,k]=np.einsum('pa,pa->p',Kq,pw[:,i]); J[:,k,i]+=np.einsum('pa,pa->p',Kq,dp[:,i])
        J[:,k,j]+=np.einsum('pa,pab,pb->p',pw[:,i],K[:,k],dp[:,j])
    return F,J
def solve(v,edges,C,r,t,seed=0,verbose=False,tol=1e-6):
    rng=np.random.default_rng(seed); c=lambda *s:rng.normal(size=s)+1j*rng.normal(size=s)
    Ms=[mob(rng) for _ in range(v)];Ts=[T3(M) for M in Ms]
    K1=[];K0=[];roots=[]
    for k,(i,j) in enumerate(edges):
        K=edgeK(C[i],C[j],r[i],r[j],t[k]); K=Ts[i].T@K@Ts[j]; K1.append(K/np.linalg.norm(K))
        ro=c(2,2)*0.7; roots.append(ro); p=[np.array([x[0]*x[1],-(x[0]+x[1]),1]) for x in ro]
        Q=np.outer(p[0],p[1])*np.exp(2j*np.pi*rng.random()); K0.append(Q/np.linalg.norm(Q))
    K1=np.array(K1);K0=np.array(K0)
    S=[]
    for o in orientations(v,edges):
        for ch in itertools.product((0,1),repeat=len(edges)):
            w=np.zeros(v,complex)
            for k,s in enumerate(o): w[edges[k][s]]=roots[k][s][ch[k]]
            S.append(w)
    W=np.array(S);P=len(W);u=np.zeros(P) # u: tau=1-exp-like param
    # parametrize tau = 1 - e^{-u}; go to u=umax
    umax=np.log(1e9);h=np.full(P,0.02);act=np.ones(P,bool)
    def KK(u):
        e=np.exp(-u)[:,None,None,None]; return e*K0[None]+(1-e)*K1[None]
    def tang(u,W):
        K=KK(u);F,J=ev(K,edges,W); e=np.exp(-u)[:,None,None,None]
        dF,_=ev(e*(K1-K0)[None],edges,W); return -np.linalg.solve(J,dF[...,None])[...,0]
    it=0;dead=np.zeros(P,bool)
    while act.any() and it<60000:
        it+=1; I=np.where(act)[0]; w0=W[I];u0=u[I];hh=np.minimum(h[I],umax-u0);H=hh[:,None]
        try:
            k1=tang(u0,w0);k2=tang(u0+hh/2,w0+H/2*k1);k3=tang(u0+hh/2,w0+H/2*k2);k4=tang(u0+hh,w0+H*k3)
        except np.linalg.LinAlgError: h[I]*=.5; continue
        w=w0+H/6*(k1+2*k2+2*k3+k4); pred=w.copy(); K=KK(u0+hh)
        for q in range(3):
            F,J=ev(K,edges,w); d=np.linalg.solve(J,F[...,None])[...,0]; w=w-d
        ok=(np.abs(d).max(1)<1e-9*(1+np.abs(w).max(1)))&(np.abs(w-pred).max(1)<tol*(1+np.abs(w).max(1)))
        g=I[ok];W[g]=w[ok];u[g]=u0[ok]+hh[ok];h[g]=np.minimum(h[g]*1.5,1.0);b=I[~ok];h[b]*=.4
        act=(u<umax-1e-12)&~dead
        bad=act&(h<1e-11); dead|=bad; act&=~dead
    # polish at tau=1
    K=np.repeat(K1[None],P,0);Wf=W.copy();good=np.zeros(P,bool)
    for p in range(P):
        w=W[p:p+1].copy()
        try:
            for q in range(6):
                F,J=ev(K[:1],edges,w); d=np.linalg.solve(J,F[...,None])[...,0]; w=w-d
            good[p]=np.abs(d).max()<1e-10*(1+abs(w).max()) and np.abs(w-W[p]).max()<1e-3*(1+abs(w).max())
            cond=np.linalg.cond(J[0]); good[p]&=cond<1e10
            Wf[p]=w
        except np.linalg.LinAlgError: pass
    Z=np.zeros_like(W);tor=np.ones(P,bool)
    for i in range(v):
        a,b,cc,d=Ms[i].ravel(); num=a*Wf[:,i]+b;den=cc*Wf[:,i]+d
        n=np.hypot(abs(num),abs(den)); tor&=(abs(num)/n>1e-6)&(abs(den)/n>1e-6); Z[:,i]=num/den
    done=~act&~dead
    sols=Z[good&tor&done]
    # dedupe
    uniq=[]
    for z in sols:
        if all(np.abs(z-y).max()>1e-7*(1+np.abs(z).max()) for y in uniq): uniq.append(z)
    return dict(paths=P,finished=int(done.sum()),torus=len(sols),distinct=len(uniq),sols=np.array(uniq),
                rest=P-len(sols),Z=Z)
def verify(sol,edges,C,r,t):
    X=[(C[i][0]+sol[:,i],C[i][1]+r[i]/sol[:,i]) for i in range(sol.shape[1])]
    return max(np.abs((X[i][0]-X[j][0])*(X[i][1]-X[j][1])-t[k]).max() for k,(i,j) in enumerate(edges))
def nsep(sol,C,r,i=0,j=1,tol=1e-8):
    s=(C[i][0]-C[j][0]+sol[:,i])*(C[i][1]-C[j][1]+r[i]/sol[:,i]); 
    m=[];
    for x in s:
        if all(abs(x-y)>tol*(1+abs(x)) for y in m): m.append(x)
    return len(m)
cyc=lambda n:[(i,(i+1)%n) for i in range(n)]

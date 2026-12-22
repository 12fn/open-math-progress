# For random x: t* = max{lambda_min(xx*+H): A(H)=0, tr H<=0}, |x|=1.  Own barrier code on the dual
#   min <xx*,Y>, Y in range(A*)+c I, c>=0, tr Y=1, Y>=0.
import numpy as np, sys, time
def setup(N,L,W,M,win):
    R=-(-(N+W-1)//L); V=[]
    for r in range(R):
        d=np.array([win[r*L-n] if 0<=r*L-n<W else 0 for n in range(N)],complex)
        for m in range(1,M+1):
            f=np.exp(2j*np.pi*m*np.arange(N)/N)          # conj of DFT column
            v=d.conj()*f; V.append(np.outer(v,v.conj()).ravel())
    V=np.array(V); S=np.hstack([V.real,V.imag])
    u,s,vt=np.linalg.svd(S,full_matrices=False); k=int((s>1e-9*s[0]).sum())
    B=vt[:k]; I=np.concatenate([np.eye(N).ravel(),np.zeros(N*N)])
    inr=np.linalg.norm(I-B.T@(B@I))<1e-8
    return B,k,inr
toC=lambda v,N:(v[...,:N*N]+1j*v[...,N*N:]).reshape(v.shape[:-1]+(N,N))
toR=lambda A:np.concatenate([A.reshape(A.shape[:-2]+(-1,)).real,A.reshape(A.shape[:-2]+(-1,)).imag],-1)
def solve(x,B,inr,tau_end=1e9):
    N=len(x); x=x/np.linalg.norm(x); X=np.outer(x,x.conj())
    I=np.eye(N)
    Bv=B if inr else np.vstack([B,toR(I.astype(complex))])
    Bm=toC(Bv,N); k=len(Bv); e=np.trace(Bm,axis1=1,axis2=2).real; c=Bv@toR(X)
    y=Bv@toR(I/N) if inr else None
    if not inr:
        # strictly feasible start: c=1/(2N)... Y=I/N with a bit from A A* average
        S=np.zeros(k); S[-1]=1/N; y=S
    ext=0 if inr else 1
    tau=10.
    while True:
        for it in range(60):
            Y=toC(y@Bv,N); 
            Lc=np.linalg.cholesky(Y); Li=np.linalg.inv(Lc)
            G=Li@Bm@Li.conj().T; Gv=toR(G)
            g=tau*c-np.trace(G,axis1=1,axis2=2).real; Hs=Gv@Gv.T
            if ext: g[-1]-=1/y[-1]; Hs[-1,-1]+=1/y[-1]**2
            sc=1/np.sqrt(np.diag(Hs)); Hh=Hs*sc[:,None]*sc
            sol=np.linalg.solve(Hh,np.stack([g*sc,e*sc],1))*sc[:,None]
            nu=(e@sol[:,0])/(e@sol[:,1]); dy=-(sol[:,0]-nu*sol[:,1])
            dec=dy@Hs@dy
            st=1/(1+np.sqrt(max(dec,0))) if dec>0.06 else 1.
            # larger step if possible
            if dec>0.06:
                ev=np.linalg.eigvalsh(toC(dy@Gv,N)); m=-ev[0]
                if ext: m=max(m,-dy[-1]/y[-1])
                if m>0: st=max(st,min(1,.7/m)) if tau_ok(y,dy,min(1,.7/m),Bv,N,c,tau,ext) else st
                else: st=1.
            y=y+st*dy
            if dec<1e-9: break
        if tau>=tau_end: break
        tau*=8
    # primal certificate: H = projection of (Y^-1/tau + t I - X) on ker A
    Y=toC(y@Bv,N); Yi=np.linalg.inv(Y)
    T=toR(Yi/tau+(nu/tau)*I-X); H=T-B.T@(B@T); H=toC(H,N); H=(H+H.conj().T)/2
    trH=np.trace(H).real
    lam=np.linalg.eigvalsh(X+H)[0]
    # dual certificate: project y on {Yx=0}
    Q=np.array([b@x for b in Bm]).T; Q=np.vstack([Q.real,Q.imag])
    u,s,vt=np.linalg.svd(Q,full_matrices=False); r=(s>1e-10*s[0]).sum(); 
    y2=y-vt[:r].T@(vt[:r]@y); Y2=toC(y2@Bv,N); ev=np.linalg.eigvalsh(Y2)
    cOK=True if inr else y2[-1]>-1e-12
    return lam,trH,np.linalg.norm(H),ev[0],ev[1],np.linalg.norm(Y2@x),cOK,x.conj()@Y@x
def tau_ok(y,dy,s,Bv,N,c,tau,ext):
    def f(z):
        Y=toC(z@Bv,N); sg,ld=np.linalg.slogdet(Y); return tau*(c@z)-ld-(np.log(z[-1]) if ext else 0)
    try: return f(y+s*dy)<f(y)
    except Exception: return False
def run(N,L,W,M,n,seed,kind='C',window='rect'):
    rng=np.random.default_rng(seed); 
    mk=lambda n:rng.normal(size=n)+1j*rng.normal(size=n)
    win=np.ones(W) if window=='rect' else None
    if window=='rect': B,k,inr=setup(N,L,W,M,win)
    F=S=U=0; ts=[]; l2=[];t0=time.time()
    for i in range(n):
        if window!='rect': B,k,inr=setup(N,L,W,M,mk(W))
        x=mk(N) if kind=='C' else rng.normal(size=N)
        try: lam,trH,nH,e0,e1,res,cOK,val=solve(x,B,inr)
        except np.linalg.LinAlgError: U+=1; continue
        fail=lam>1e-7 and trH<1e-10 and nH>1e-4
        suc=e0>-1e-11 and e1>1e-7 and res<1e-10 and cOK
        if fail and suc: raise SystemExit('contradiction')
        if fail:F+=1; ts.append(lam)
        elif suc:S+=1; l2.append(e1)
        else:U+=1; print('   undecided',i,lam,trH,nH,e0,e1,res,cOK,val)
    q=lambda a:np.array2string(np.quantile(a,[0,.1,.5,.9,1]),precision=2) if a else '-'
    print(f'N={N} L={L} W={W} M={M} {kind} {window} dim={k} traceInRange={inr}: n={n} strictfail={F} certified-unique={S} undecided={U} | margin q {q(ts)} | dual lam2 q {q(l2)} | {time.time()-t0:.0f}s',flush=True)
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='x0':
        B,k,inr=setup(16,4,8,16,np.ones(8)); x=np.array([-4,1,-3,-4,3,-3,4,-4,-1,3,-6,1,2,-2,6,-1.]); r=solve(x+0j,B,inr); print(r,'unscaled margin',r[0]*184)
    else: run(*map(int,a[:6]),*a[6:])

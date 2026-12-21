"""Own total-degree homotopy continuation (numpy only) for the physical signed system
in variables (x,y,s_1..s_n), s_i=1/r_i:
  s_i^2 ((x-p_i)^2+(y-q_i)^2) - 1 = 0,  x - sum m_i (x-p_i) s_i^3 = 0,  y - sum m_i (y-q_i) s_i^3 = 0.
All n+2 equations have degree 4 -> 4^(n+2) paths. Start system z_k^4 - 1, gamma trick."""
import numpy as np, sys, itertools, json
def make(P,Q,M):
    n=len(P)
    def F(v):
        x,y,s=v[0],v[1],v[2:]
        d=(x-P)**2+(y-Q)**2
        return np.concatenate([s**2*d-1,[x-np.sum(M*(x-P)*s**3), y-np.sum(M*(y-Q)*s**3)]])
    def J(v):
        x,y,s=v[0],v[1],v[2:]; N=n+2; Jm=np.zeros((N,N),complex)
        d=(x-P)**2+(y-Q)**2
        for i in range(n):
            Jm[i,0]=s[i]**2*2*(x-P[i]); Jm[i,1]=s[i]**2*2*(y-Q[i]); Jm[i,2+i]=2*s[i]*d[i]
        Jm[n,0]=1-np.sum(M*s**3); Jm[n+1,1]=1-np.sum(M*s**3)
        for i in range(n):
            Jm[n,2+i]=-3*M[i]*(x-P[i])*s[i]**2; Jm[n+1,2+i]=-3*M[i]*(y-Q[i])*s[i]**2
        return Jm
    return F,J
def track(F,J,v0,gamma,N):
    G=lambda v: v**4-1; JG=lambda v: np.diag(4*v**3)
    H=lambda v,t:(1-t)*gamma*G(v)+t*F(v)
    Hv=lambda v,t:(1-t)*gamma*JG(v)+t*J(v)
    Ht=lambda v,t:F(v)-gamma*G(v)
    t=0.0; v=v0.astype(complex); h=0.01
    while t<1:
        h=min(h,1-t)
        # RK4 predictor on dv/dt = -Hv^{-1} Ht
        def vel(v,t): return -np.linalg.solve(Hv(v,t),Ht(v,t))
        try:
            k1=vel(v,t);k2=vel(v+h/2*k1,t+h/2);k3=vel(v+h/2*k2,t+h/2);k4=vel(v+h*k3,t+h)
        except np.linalg.LinAlgError: return None
        w=v+h/6*(k1+2*k2+2*k3+k4); tn=t+h; ok=False
        for it in range(6):
            try: dw=np.linalg.solve(Hv(w,tn),H(w,tn))
            except np.linalg.LinAlgError: break
            w=w-dw
            if np.linalg.norm(dw)<1e-10*(1+np.linalg.norm(w)): ok=True; break
        if ok and np.linalg.norm(w-v)<0.1*(1+np.linalg.norm(v)):
            v=w; t=tn; h=min(h*1.6,0.05)
            if np.linalg.norm(v)>1e7: return None   # diverging
        else:
            h/=2
            if h<1e-13: return None
    return v
def solve(P,Q,M,seed):
    P,Q,M=map(np.array,(P,Q,M)); n=len(P); F,J=make(P,Q,M)
    rng=np.random.default_rng(seed); gamma=np.exp(2j*np.pi*rng.random())
    roots=[np.exp(2j*np.pi*k/4) for k in range(4)]; sols=[]
    for start in itertools.product(roots,repeat=n+2):
        v=track(F,J,np.array(start),gamma,n+2)
        if v is None: continue
        for _ in range(20):
            try: v=v-np.linalg.solve(J(v),F(v))
            except np.linalg.LinAlgError: break
        if np.linalg.norm(F(v))<1e-9 and np.linalg.norm(v)<1e6: sols.append(v)
    # dedupe
    uniq=[]
    for v in sols:
        if not any(np.linalg.norm(v-u)<1e-6*(1+np.linalg.norm(v)) for u in uniq): uniq.append(v)
    conds=[np.linalg.cond(J(v)) for v in uniq]
    return uniq,conds,len(sols)
if __name__=='__main__':
    n=int(sys.argv[1]); seed=int(sys.argv[2]); rng=np.random.default_rng(1000+seed)
    P=rng.uniform(-3,3,n);Q=rng.uniform(-3,3,n);M=rng.uniform(0.2,3,n)
    uniq,conds,raw=solve(P,Q,M,seed)
    real_pos=[v for v in uniq if np.max(np.abs(v.imag))<1e-8 and np.all(v[2:].real>0)]
    print(json.dumps(dict(n=n,seed=seed,P=P.tolist(),Q=Q.tolist(),M=M.tolist(),paths=4**(n+2),converged_finite=raw,distinct=len(uniq),max_cond=float(max(conds)) if conds else None,real_positive_sheet=len(real_pos))),flush=True)

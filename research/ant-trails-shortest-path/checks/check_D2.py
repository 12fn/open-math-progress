"""Checks V1, V2, (D.2) and (D.7) of proof.md on random networks. Model stepped from its definition (edge flows).
The constant C_E of the proof is very generous, so the size really needed is bounded here as well.
usage: check_D2.py seed graphs t0factor"""
import sys, math, random
if not __debug__: sys.exit("refuses to run under -O")
seed, ngraph = int(sys.argv[1]), int(sys.argv[2]); R=random.Random(seed)
def paths(E,s,d,n):
    adj={v:[] for v in range(n)}
    for i,(u,v) in enumerate(E): adj[u].append((v,i))
    out=[]
    def go(v,seen,es):
        if v==d: out.append(list(es)); return
        for w,i in adj[v]:
            if w not in seen: go(w,seen|{w},es+[i])
    go(s,{s},[]); return out
def setup():
    while True:
        n=R.randint(4,7); s,d=0,n-1
        E=[(u,v) for u in range(n) for v in range(n) if u!=v and v!=s and u!=d and R.random()<.45]
        m=[R.choice([1.0,1.0,R.uniform(.4,.97),R.uniform(.4,.97)]) for _ in range(n)]; m[s]=m[d]=1.0
        P=paths(E,s,d,n)
        if len(P)<2: continue
        # every directed cycle lossy: lossless interior vertices must induce an acyclic graph
        L={v for v in range(1,n-1) if m[v]==1.0}; ch=True
        while ch:
            ch=False
            for v in list(L):
                if not any(E_[1]==v and E_[0] in L for E_ in E): L.discard(v); ch=True
        if L: continue
        sv=[]
        for p in P:
            x=1.0
            for i in p[:-1]: x*=m[E[i][1]]
            sv.append(x)
        o=sorted(range(len(P)),key=lambda i:-sv[i])
        if sv[o[1]]>.93*sv[o[0]] or len(P[o[0]])<2: continue
        return n,s,d,E,m,P[o[0]],sv[o[0]]
def cyc(E,n):
    # has a directed cycle?
    L=set(range(n)); ch=True
    while ch:
        ch=False
        for v in list(L):
            if not any(e[1]==v and e[0] in L for e in E): L.discard(v); ch=True
    return bool(L)
# --- vertex lemma ---
wm=1e9
for _ in range(200000):
    X=math.exp(R.uniform(-4,4)); m=R.choice([1.0,R.uniform(.05,.999)])
    pm=X/(1+X); X2=m*m*X; pj=X2/(1+X2); bj=1-pm; bp=1-pj
    rs=pj/(m*pm); y=math.log(rs)+R.choice([-1,1])*math.exp(R.uniform(-8,1.7)); rho=math.exp(y)
    Phi,Psi=math.exp(R.uniform(-5,5)),math.exp(R.uniform(-5,5))
    ph,bh=m*rho*Phi,m/rho*Psi
    def T(g): return ph/pj+bh/bj-Phi/pm-Psi/bp-g*(Phi+bh-ph-Psi)
    sc=1e-9*(ph/pj+bh/bj+Phi/pm+Psi/bp+1)
    if m<1:
        z1,z2=m*rs,m/rs; x=y-math.log(rs); P=(1-z1)/pj; Q=(1-z2)/bj
        if x>=0: g=1/bj-Q/(1-m/rho); t=Phi*(z1*x*x/2 if m*rho<1 else P)
        else: g=-1/pj+P/(1-m*rho); t=Psi*(z2*x*x/2 if m/rho<1 else Q)
        assert g*x>=-1e-9 and abs(g)<=max(1/pj,1/bj)*(1+1e-9)
        assert T(g)>=t-sc*10,(m,X,y,T(g),t)
        wm=min(wm,(T(g)-t)/sc)
    else:
        assert T(1/bj if y>0 else -1/pj)>=-sc
        Lam=math.exp(R.uniform(0,6)); g=max(-1/pj,min(1/bj,Lam*y)); s=1-math.exp(-abs(y))
        if g!=Lam*y: assert T(g)>=abs(y)*(Phi if y>0 else Psi)/(pj*bj)-sc
        else: assert T(g)>=s*(-abs(Phi/pj-Psi/bj)+Lam*abs(y)*(Phi+Psi))-sc; assert T(g)>=-s*max(Phi/pj,Psi/bj)-sc
print("vertex lemma ok, smallest slack/tol",wm)
# --- graphs ---
res={}; ncyc=nll=0
for gi in range(ngraph):
    n,s,d,E,m,Ps,mu=setup(); ncyc+=cyc(E,n); vs=[s]+[E[i][1] for i in Ps]; k=len(Ps); nll+=any(m[v]==1 for v in vs[1:-1])
    f,b=math.exp(R.uniform(-1,1)),math.exp(R.uniform(-1,1))
    X=[f/(b*mu)]
    for j in range(1,k): X.append(m[vs[j]]**2*X[-1])
    ps=[x/(1+x) for x in X]; bs=[None]+[1-ps[j-1] for j in range(1,k+1)]
    ys=[None]+[math.log(ps[j]/(m[vs[j]]*ps[j-1])) for j in range(1,k)]
    Lam=3.0
    def g(j,y):
        mm=m[vs[j]]
        if mm==1: return max(-1/ps[j],min(1/bs[j],Lam*y))
        r=math.exp(y)
        return 1/bs[j]-(1/bs[j]-1/bs[j+1])/(1-mm/r) if y>=ys[j] else -1/ps[j]+(1/ps[j]-1/ps[j-1])/(1-mm*r)
    def G(j,y):
        mm=m[vs[j]]
        if mm==1:
            hi=1/bs[j]; lo=1/ps[j]; a=abs(y); c=hi if y>=0 else lo; y1=c/Lam
            return Lam*y*y/2 if a<=y1 else c*c/(2*Lam)+c*(a-y1)
        # integral of 1/(1-m e^-y) is log(e^y-m); of 1/(1-m e^y) is y-log(1-m e^y)
        a=ys[j]
        if y>=a: return (y-a)/bs[j]-(1/bs[j]-1/bs[j+1])*(math.log(math.exp(y)-mm)-math.log(math.exp(a)-mm))
        H=lambda t:t-math.log(1-mm*math.exp(t))
        return -(y-a)/ps[j]+(1/ps[j]-1/ps[j-1])*(H(y)-H(a))
    p0=[math.exp(R.uniform(-3,1)) for _ in E]
    for eps in (.1,.03,.01,.003):
        p=list(p0); F=[0.]*n; B=[0.]*n; F[s]=f; B[d]=b
        for v in range(1,n-1): F[v]=R.uniform(0,1); B[v]=R.uniform(0,1)
        for v in range(n):   # vertices without usable edges carry nothing
            if not any(e[0]==v for e in E): F[v]=0.
            if not any(e[1]==v for e in E): B[v]=0.
        if True:
            F[s]=f;B[d]=b
        def io(p):
            o=[0.]*n;i=[0.]*n
            for e,(u,v) in enumerate(E): o[u]+=p[e]; i[v]+=p[e]
            return o,i
        ou,inn=io(p); in0,B0=list(inn),list(B)
        rec=[]; T=int(30/eps); worst=-1e9; K=0; hist=[]
        for t in range(T+1):
            ph=[F[v]/ou[v] if ou[v] else 0. for v in range(n)]; be=[B[v]/inn[v] if inn[v] else 0. for v in range(n)]
            ff=[p[e]*ph[u] for e,(u,v) in enumerate(E)]; bb=[p[e]*be[v] for e,(u,v) in enumerate(E)]
            F2=[0.]*n;B2=[0.]*n
            for e,(u,v) in enumerate(E): F2[v]+=ff[e]; B2[u]+=bb[e]
            arr_d,arr_s=F2[d],B2[s]
            Phi={j:F2[vs[j]]/inn[vs[j]] for j in range(1,k)}; Psi={j:B2[vs[j]]/ou[vs[j]] for j in range(1,k)}
            F2=[m[v]*F2[v] for v in range(n)]; B2=[m[v]*B2[v] for v in range(n)]; F2[s]=f;B2[d]=b
            hist.append((ph,be,list(p),ou,inn,Phi,Psi,arr_s,arr_d))
            p=[(1-eps)*p[e]+eps*(ff[e]+bb[e]) for e in range(len(E))]
            ou2,in2=io(p)
            for v in range(1,n-1):
                if ou2[v] and inn[v]:
                    assert m[v]*inn[v]<=(1+1e-12)*(ou2[v]/(1-eps)**2+(in0[v]+B0[v]*eps/(1-eps))*(1-eps)**t),("D.2",v,t)
            F,B,ou,inn=F2,B2,ou2,in2
        t0=int(float(sys.argv[3])/eps); hist=hist[t0:]
        K=max(max(h[0]) for h in hist); K=max(K,max(max(h[1]) for h in hist),1.)
        def val(h):
            ph,be,p,ou,inn,Phi,Psi,as_,ad=h
            fj=[ph[v] for v in vs[:-1]]; bj=[None]+[be[v] for v in vs[1:]]
            pe=[None]+[p[i] for i in Ps]; W=math.log(pe[1])/bs[1]+math.log(pe[k])/ps[k-1]-ou[s]/(b*mu)-inn[d]/(f*mu)
            Y2=0;D=(1-pe[1]/ou[s])+(1-pe[k]/inn[d]);Tj=0
            for j in range(1,k):
                v=vs[j]; o,i=ou[v],inn[v]; y=math.log(i/o); gg=g(j,y); mm=m[v]; rho=i/o
                W+=math.log(pe[j]/i)/ps[j-1]+math.log(pe[j+1]/o)/bs[j+1]-G(j,y)
                W+=eps*(fj[j]/ps[j]+math.log(o)+gg*(fj[j]-ps[j])+bj[j]/bs[j]+math.log(i)-gg*(bj[j]-bs[j]))
                Y2+=(y-ys[j])**2; D+=2-pe[j]/i-pe[j+1]/o
                a,c=mm*rho*Phi[j],mm/rho*Psi[j]
                Tj+=a/ps[j]+c/bs[j]-Phi[j]/ps[j-1]-Psi[j]/bs[j+1]-gg*(Phi[j]+c-a-Psi[j])
            Del=sum(abs(fj[j]-ps[j]) for j in range(k))+sum(abs(bj[j]-bs[j]) for j in range(1,k+1))
            S=(fj[0]-ps[0])**2/(bs[1]*fj[0]*ps[0])+(bj[k]-bs[k])**2/(ps[k-1]*bj[k]*bs[k])+(b*mu-as_)/(b*mu)+(f*mu-ad)/(f*mu)+Tj
            return W,S,(Del+K*D)**2,Y2
        prev=val(hist[0])
        for h in hist[1:]:
            cur=val(h); den=prev[2]+cur[2]+prev[3]
            if den>1e-7: worst=max(worst,(eps*prev[1]-(cur[0]-prev[0]))/(eps**2*den))
            prev=cur
        w_=min(min(ps),min(bs[1:])); La=max([Lam]+[max((1-0)*(mz2:=m[vs[j]]/math.exp(ys[j]))/(bs[j]*(1-mz2)),(mz1:=m[vs[j]]*math.exp(ys[j]))/(ps[j]*(1-mz1))) for j in range(1,k) if m[vs[j]]<1])
        CE=12*k*(1/w_+K*La+1)
        assert worst<=CE,("D.7",gi,eps,worst,CE)
        r=res.setdefault(eps,[-1e9,0,0]); r[0]=max(r[0],worst); r[1]=max(r[1],worst/CE); r[2]=max(r[2],K)
print("graphs",ngraph,"with cycles",ncyc,"zero-loss vertex on P*",nll)
for e in res: print("eps",e,"largest needed constant %.3f, as fraction of C_E %.4f, largest K %.2f"%tuple(res[e]))
assert max(r[0] for r in res.values())<.1,"the constant in (D.7) is larger than seen before"; print("ALL OK")

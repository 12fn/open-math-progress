import mpmath as mp, subprocess, sys
mp.mp.dps=45
from concurrent.futures import ThreadPoolExecutor
def mat(L): return mp.matrix([[mp.mpf(x) for x in r] for r in L])
def top(B,d):
    n=len(d); H=mp.matrix(n,n)
    for i in range(n):
        for j in range(n): H[i,j]=B[i,j]/mp.sqrt(d[i]*d[j])
    E,V=mp.eigsy(H); k=max(range(n),key=lambda i:E[i])
    x=[V[i,k]/mp.sqrt(d[i]) for i in range(n)]; s=mp.sign(sum(x)); nr=mp.sqrt(sum(a*a for a in x))
    return E[k],[s*a/nr for a in x]
def lam(B,d):
    n=len(d);A=B.copy()
    for i in range(n):A[i,i]-=d[i]
    E,V=mp.eigsy(A); return max(E)
def setup(B0,d,eps):
    n=len(d); d=[mp.mpf(x) for x in d]; eps=mp.mpf(eps)
    r,x=top(B0,d); B=B0*((1+eps)/r)
    w=eps*sum(d[i]*x[i]**2 for i in range(n)); ga=w/sum(d[i]*x[i]**3 for i in range(n))
    v=mp.matrix([ga*a for a in x])
    for it in range(30):
        Bv=B*v; F=mp.matrix([(1-v[i])*Bv[i]-d[i]*v[i] for i in range(n)])
        J=mp.matrix(n,n)
        for i in range(n):
            for j in range(n): J[i,j]=(1-v[i])*B[i,j]-((d[i]+Bv[i]) if i==j else 0)
        s=mp.lu_solve(J,F); v=v-s
        if mp.norm(s)<mp.mpf(10)**-42*mp.norm(v): break
    assert all(a>0 for a in v)
    return B,d,eps,x,w,v
S=lambda a: mp.nstr(mp.mpf(a),40,min_fixed=0,max_fixed=0)
def call(N,mode,B,d,vi,v0,w,w2,T,L0=0,L0a=0):
    s=[str(N),str(mode)]+[S(B[i,j]) for i in range(N) for j in range(N)]+[S(x) for x in d]+[S(x) for x in vi]+[S(x) for x in v0]+[S(w),S(w2),S(T),S(L0),S(L0a)]
    o=subprocess.run(['./nim'],input=' '.join(s),capture_output=True,text=True).stdout.split()
    k=['I','I2','Iz','supE','supC','supAlt','tau','steps','res']
    return dict(zip(k,map(float,o)))
def run(B0,d,eps,frac,logc=0,tail=45):
    """v(0)=exp(logc)*frac o vinf"""
    B,d,eps,x,w,v=setup(B0,d,eps); n=len(d); c=mp.exp(mp.mpf(logc))
    if not isinstance(frac,(list,tuple)): frac=[frac]*n
    v0=[c*mp.mpf(frac[i])*v[i] for i in range(n)]
    c0=sum(v0[i]*v[i] for i in range(n))/sum(a*a for a in v)
    la=lam(B,d); L0=mp.log(c0)-mp.log1p(-c0); L0a=L0; T=tail-mp.log(c0)
    if c0<mp.mpf(10)**-34:   # linear phase solved exactly by the spectral formula until c ~ 1e-32 (dropped terms O(1e-32))
        t1=(-mp.log(c0)-74)/la
        A=B.copy()
        for i in range(n): A[i,i]-=d[i]
        Ev,Vv=mp.eigsy(A)
        v0=[sum(Vv[i,k]*mp.exp(Ev[k]*t1)*sum(Vv[j,k]*v0[j] for j in range(n)) for k in range(n)) for i in range(n)]
        L0+=w*t1; L0a+=la*t1; T-=w*t1
    r=call(n,0,B,d,list(v),v0,w,la,T,L0,L0a); r.update(w=w,lam=lam(B,d),c0=c0,eps=eps); return r
def limit(B0,d,frac):
    n=len(d); d=[mp.mpf(x) for x in d]; r,x=top(B0,d); B=B0/r
    M=-B
    for i in range(n): M[i,i]+=d[i]
    E,V=mp.eigsy(M); k0=min(range(n),key=lambda i:abs(E[i])); idx=[i for i in range(n) if i!=k0]
    vec=lambda L: mp.matrix(L); dot=lambda a,b: sum(a[i]*b[i] for i in range(n))
    P=lambda a: vec([a[i]-dot(a,x)*x[i] for i in range(n)])
    def ap(fn,a): 
        o=mp.matrix(n,1)
        for i in idx:
            c=sum(V[j,i]*a[j] for j in range(n))*fn(E[i])
            for j in range(n): o[j]+=c*V[j,i]
        return o
    Gm=lambda a: ap(lambda e:1/e,a)
    s=sum(d[i]*x[i]**2 for i in range(n)); th=sum(d[i]*x[i]**3 for i in range(n))
    f=P([d[i]*x[i] for i in range(n)]); g=P([d[i]*x[i]**2 for i in range(n)]); h=P(B*vec([a*a for a in x]))
    Kf=dot(f,Gm(f))/s**2; Kg=dot(g+h,Gm(g))/th**2; ka=mp.sqrt(dot(Gm(g),Gm(g)))/th
    out=dict(Kf=Kf,Kg=Kg,kappa=ka,s=s,th=th)
    if frac is None: return out
    if not isinstance(frac,(list,tuple)): frac=[frac]*n
    z=[mp.mpf(frac[i])*x[i] for i in range(n)]; p=dot(z,x); u=P(z)
    par=mp.sqrt(dot(u,u))<mp.mpf(10)**-25
    fast=J0=mp.mpf(0)
    if not par:
        with mp.workdps(20):
            Y=lambda t: ap(lambda e:mp.exp(-e*t),u)
            pts=[0,1,3,8,20,60,200]
            fast=mp.quad(lambda t: mp.sqrt(dot(Y(t),Y(t))),pts)
            def qf(t):
                y=Y(t); By=B*y; return sum(x[i]*y[i]*By[i] for i in range(n))
            cub=mp.quad(qf,pts); Gu=Gm(u)
            J0=(sum(((1-p)*g[i]-p*h[i])*Gu[i] for i in range(n))-cub)/(p*th)
    H=lambda q: J0/(1-p)+Kf*mp.log(q*(1-p)/(p*(1-q)))-Kg*mp.log((1-p)/(1-q))
    with mp.workdps(20): slow=mp.quad(lambda q: mp.sqrt(ka**2+H(q)**2),mp.linspace(p,1,9))
    out.update(fast=fast,slow=slow,lim=fast+slow,p=p,J=J0); return out
NET={
 'P3w':(mat([[0,1,0],[1,0,'0.6'],[0,'0.6',0]]),['1','1.7','0.6']),
 'T4':(mat([[0,1,'0.5',0],[1,'0.3','0.8',0],['0.5','0.8',0,'1.2'],[0,0,'1.2',0]]),['0.5','1.3','0.9','2']),
 'C5':(mat([[0,1,0,0,1],[1,0,1,0,0],[0,1,0,1,0],[0,0,1,0,1],[1,0,0,1,0]]),['1']*5),
 'C5d':(mat([[0,1,0,0,1],[1,0,1,0,0],[0,1,0,1,0],[0,0,1,0,1],[1,0,0,1,0]]),['1','1.4','0.8','1.1','0.7']),
 'P3e':(mat([[0,1,0],[1,0,'0.6'],[0,'0.6',0]]),['1','1','1']),
}

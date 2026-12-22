"""Independent branch tracing at 60 digits (referee): P, F, minimum speed, energy crossing, S and A tables."""
from numerics import *
M=mp.mpf
def prep(mu,k):
    m=minima(mu,40); s=[]
    for e,v in m:
        if all(abs(e-f)>1e-7 for f,_ in s): s.append((e,v))
    e,v=s[k]; return newton(seed(v,mu),M(mu),v.tolist())
def ref(X): return config(X).tolist()
def cont(X,mu0,mu1,h=0.005):
    n=max(1,int(np.ceil(abs(float(mu1-mu0))/h)))
    for i in range(1,n+1):
        mu=M(mu0)+(M(mu1)-M(mu0))*i/n; X=newton(X,mu,ref(X))
    return X
A0=prep(3.12,0); S0=prep(3.12,1)
# near P the Jacobian is singular in the half-turn-odd direction: iterate inside the half-turn-invariant subspace
_v=config(S0); PERM=[int(np.argmin(np.linalg.norm(_v-p*[-1,-1,1],axis=1))) for p in _v]
def symm(X):
    Y=X.copy()
    for i in range(N):
        j=PERM[i]
        for k in range(3): Y[3*i+k]=(X[3*i+k]+(1 if k==2 else -1)*X[3*j+k])/2
        Y[24+i]=(X[24+i]+X[24+j])/2
    return Y
def contS(X,mu0,mu1,h=0.01):
    n=max(1,int(np.ceil(abs(float(mu1-mu0))/h))); X=symm(X)
    for i in range(1,n+1):
        mu=M(mu0)+(M(mu1)-M(mu0))*i/n; r=ref(X)
        for _ in range(40):
            F,J=system(X,mu,r); d=symm(mp.lu_solve(J,F)); X=X-d
            if mp.norm(d,mp.inf)<M(10)**-34: break
        else: raise RuntimeError('S')
    return X
# --- pitchfork : det of 34x34 Jacobian on S changes sign, simple zero
def detS(mu):
    X=contS(S0,M('3.12'),mu); return mp.det(system(X,mu,ref(X))[1]),X
P=mp.findroot(lambda m:detS(m)[0],(M('3.125'),M('3.1254')),tol=1e-28,solver='secant',maxsteps=30); XP=detS(P)[1]
print('P =',mp.nstr(P,20),' w =',mp.nstr(XP[32],20))
# --- A parametrised by the height difference of its singletons; mu unknown (bordered system)
v=config(A0); z=v[:,2]
sing=[i for i in range(N) if min(abs(z[i]-z[j]) for j in range(N) if j!=i)>1e-4]; 
i1,i2=sorted(sing,key=lambda i:z[i]); assert len(sing)==2
def sysA(Y,sig,rf):
    F,J=system(Y[:34],Y[34],rf); G=mp.matrix(35,1); K=mp.matrix(35,35)
    G[:34]=F; 
    for a in range(34):
        G[a]=F[a]
        for b in range(34): K[a,b]=J[a,b]
    K[32,34]=-1; K[34,3*i2+2]=1;K[34,3*i1+2]=-1; G[34]=Y[3*i2+2]-Y[3*i1+2]-sig
    return G,K
def solA(Y,sig):
    rf=ref(Y)
    for _ in range(40):
        G,K=sysA(Y,sig,rf); d=mp.lu_solve(K,G); Y=Y-d
        if mp.norm(d,mp.inf)<M(10)**-34: break
    else: raise RuntimeError
    e=mp.matrix(35,1); e[34]=1
    return Y,mp.lu_solve(sysA(Y,sig,ref(Y))[1],e)   # tangent d/dsigma
def tpar(Y):
    r=[mp.sqrt(Y[3*i]**2+Y[3*i+1]**2)/(1+Y[3*i+2]) for i in (i1,i2)]
    return 100*((r[0]-r[1])/2)**2
Y=mp.matrix(35,1); 
for a in range(34): Y[a]=A0[a]
Y[34]=M('3.12'); sig=Y[3*i2+2]-Y[3*i1+2]; Y0=Y.copy(); s0=sig
rows=[]; 
def trace(Y,sig,step,stop):
    while (sig-stop)*step<0:
        sig+=step; Y,T=solA(Y,sig); rows.append((sig,Y.copy(),T.copy()))
Y,T=solA(Y,sig); rows.append((sig,Y.copy(),T.copy()))
trace(Y0.copy(),s0,M('-0.01'),M('0.012')); trace(Y0.copy(),s0,M('0.005'),s0+M('0.02'))
rows.sort(key=lambda r:r[0])
print('\n  sigma      t        mu          w        min eig(12)  #neg  max Re lin')
for s,Y,T in rows:
    a,b,l=spectra(Y[:34]); 
    print(f'{float(s):8.4f} {float(tpar(Y)):8.4f} {float(Y[34]):.8f} {float(Y[32]):.8f} {b[0]:+.6f} {sum(b<0)} {sum(a<0)} {max(l.real):.5f}')
def rootT(k):
    for (s,Y,T),(s2,Y2,T2) in zip(rows,rows[1:]):
        if T[k]*T2[k]<0:
            f=lambda x:solA(Y,x)[1][k]
            x=mp.findroot(f,(s,s2),tol=1e-26,solver='secant',maxsteps=40); return solA(Y,x)
for k,n in ((34,'F (dmu=0)'),(32,'min speed')):
    Y,_=rootT(k); print('\n',n,'mu=',mp.nstr(Y[34],20),'w=',mp.nstr(Y[32],20),'t=',mp.nstr(tpar(Y),16))
# --- energy crossing
f=lambda m:Hmp(cont(A0,M('3.12'),m))-Hmp(contS(S0,M('3.12'),m))
x=mp.findroot(f,(M('3.0735'),M('3.0736')),tol=1e-28,solver='secant'); print('\ncrossing mu*=',mp.nstr(x,20))
for m in ('3.06','3.12'):
    print(m,'w_A',mp.nstr(cont(A0,M('3.12'),M(m))[32],15),'w_S',mp.nstr(contS(S0,M('3.12'),M(m))[32],15),'H_A-H_S',mp.nstr(f(M(m)),8))
print('\nS table: mu w mineig');
for m in ('2.60','2.61','2.62','2.65','2.8','3.0','3.04','3.05','3.065','3.0655','3.08','3.1','3.12','3.13','3.15'):
    try: X=contS(S0,M('3.12'),M(m)); a,b,l=spectra(X); print(m,mp.nstr(X[32],10),f'{b[0]:+.6f} neg {sum(b<0)} maxRe {max(l.real):.5f}')
    except Exception as e: print(m,'fail',e)

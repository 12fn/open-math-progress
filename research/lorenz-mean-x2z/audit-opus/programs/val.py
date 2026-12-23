# Referee's own Newton-Kantorovich validation.  Own approximate solutions (numpy Newton started from shoot.json),
# Jacobian obtained from F itself by exact polarisation DF(u)h=(F(u+h)-F(u-h))/2 (F is quadratic), so no hand-coded derivative.
# Page builder's note: one change was made. The last end point was 1693592/10000000, just beyond the crossing, where the
# run stopped with an assertion error.  It is now 169359/1000000, the end point the referee used in val2.py.
import sys,json,numpy as np
from fractions import Fraction as Fr
from flint import arb,acb,acb_poly,acb_mat,arb_poly,fmpq,ctx
ctx.prec=110
K=44; D=5; SB=2*D+3   # s-degree of ubar; block length for Kronecker in s
q=lambda x:arb(fmpq(Fr(x).numerator,Fr(x).denominator)); BE=q('8/3'); up=lambda z:z.abs_upper(); I=acb(0,1)
def tot(l):
    s=arb(0)
    for x in l:s+=x
    return s
odd=[k for k in range(-K,K+1) if k%2]; evn=[k for k in range(-K,K+1) if k%2==0]
# ---------- float Newton
def Ffl(u,e):
    n=len(odd); w,l1,l2=u[:3]; a,b=np.zeros(2*K+1,complex),np.zeros(2*K+1,complex); c=np.zeros(2*K+1,complex)
    a[[k+K for k in odd]]=u[3:3+n]; b[[k+K for k in odd]]=u[3+n:3+2*n]; c[[k+K for k in evn]]=u[3+2*n:]
    k=np.arange(-K,K+1); ac=np.convolve(a,c)[K:3*K+1]; ab=np.convolve(a,b)[K:3*K+1]; m=lambda f:np.sum(f*f[::-1])
    d=(k==0)
    f1=1j*w*k*a-10*(b-e*a); f2=1j*w*k*b-(1+e*e)*a+e*b+ac+l1*b; f3=1j*w*k*c-ab+8/3*e*c+l2*d
    return np.concatenate([[1j*(a[K+1]-a[K-1]),m(a)-8/3*c[K],m(b)+8/3*m(c)-8/3*(1+e*e)*c[K]],f1[[j+K for j in odd]],f2[[j+K for j in odd]],f3[[j+K for j in evn]]])
def Jfl(u,e):
    n=len(u); J=np.zeros((n,n),complex)
    for j in range(n):
        h=np.zeros(n,complex);h[j]=1; J[:,j]=(Ffl(u+h,e)-Ffl(u-h,e))/2
    return J
def solve(u,e):
    for _ in range(12):
        dx=np.linalg.solve(Jfl(u,e),-Ffl(u,e)); u=u+dx
        if np.sum(abs(dx))<1e-13: break
    assert np.sum(abs(dx))<1e-11,(e,np.sum(abs(dx)))
    n=len(odd); v=u.copy(); v[:3]=u[:3].real
    for lo,hi in((3,3+n),(3+n,3+2*n),(3+2*n,len(u))): v[lo:hi]=(u[lo:hi]+np.conj(u[lo:hi][::-1]))/2
    return v
def start():
    from scipy.integrate import solve_ivp
    g=[float(x) for x in json.load(open('shoot.json'))['100']]; e=1/np.sqrt(99.)
    M=512; t=np.arange(M)*2*g[2]/M
    y=solve_ivp(lambda t,u:[10*(u[1]-e*u[0]),(1+e*e)*u[0]-e*u[1]-u[0]*u[2],u[0]*u[1]-8/3*e*u[2]],[0,2*g[2]],[0,g[0],g[1]],t_eval=t,rtol=1e-12,atol=1e-13).y
    f=np.fft.fft(y,axis=1)/M; ph=np.angle(f[0,1]); co=lambda i,k:f[i,k%M]*np.exp(-1j*k*ph)
    return np.concatenate([[np.pi/g[2],0,0],[co(0,k) for k in odd],[co(1,k) for k in odd],[co(2,k) for k in evn]]),e
# ---------- rigorous part.  u: dict name->{k: acb_poly in s}
Z0=acb_poly([])
def pack(S,m):   # z-exponent (k+m), block SB' in s
    L=SB; v=[acb(0)]*((2*m+1)*L)
    for k,p in S.items():
        for j,cc in enumerate(p.coeffs()): v[(k+m)*L+j]=cc
    return acb_poly(v)
def conv(PA,PB,m1,m2):
    c=(PA*PB).coeffs(); L=SB; R={}
    for i in range(0,len(c),L):
        p=acb_poly(c[i:i+L]); R[i//L-m1-m2]=p
    return R
def F(u,e,Kk):
    w,l1,l2=u['w'],u['l1'],u['l2']; a,b,c=u['a'],u['b'],u['c']; g=lambda S,k:S.get(k,Z0)
    pa,pb,pc=pack(a,Kk),pack(b,Kk),pack(c,Kk); ac=conv(pa,pc,Kk,Kk); ab=conv(pa,pb,Kk,Kk)
    m=lambda S:sum((S[k]*S.get(-k,Z0) for k in S),Z0); e2=1+e*e; R={}
    R['w',0]=I*(g(a,1)-g(a,-1)); R['l1',0]=m(a)-BE*g(c,0); R['l2',0]=m(b)+BE*m(c)-BE*e2*g(c,0)
    for k in range(-2*Kk,2*Kk+1):
        if k%2:
            R['a',k]=I*k*(w*g(a,k))-10*(g(b,k)-e*g(a,k))
            R['b',k]=I*k*(w*g(b,k))-e2*g(a,k)+e*g(b,k)+g(ac,k)+l1*g(b,k)
        else:
            R['c',k]=I*k*(w*g(c,k))-g(ab,k)+BE*e*g(c,k)+(l2 if k==0 else Z0)
    return R
def box(lo,hi,u0):
    lo,hi=Fr(lo),Fr(hi); mid,rad=(lo+hi)/2,(hi-lo)/2; E=acb_poly([acb(q(mid)),acb(q(rad))])
    nodes=np.cos(np.pi*(np.arange(D+1)+.5)/(D+1)); vals=[]; u=u0
    order=np.argsort(nodes) if DESC==0 else np.argsort(-nodes)
    sol={}
    for i in order: u=solve(u,float(mid)+float(rad)*nodes[i]); sol[i]=u
    W=np.linalg.solve(np.vander(nodes,D+1,increasing=True),np.array([sol[i] for i in range(D+1)])); um=solve(sol[order[(D+1)//2]],float(mid))
    lab=[('w',0),('l1',0),('l2',0)]+[('a',k) for k in odd]+[('b',k) for k in odd]+[('c',k) for k in evn]
    W[:,1:3]=0; ub={'a':{},'b':{},'c':{}}
    for i,(n,k) in enumerate(lab):
        p=acb_poly([acb(float(W[j,i].real),float(W[j,i].imag)) for j in range(D+1)])
        if n in 'abc': ub[n][k]=p
        else: ub[n]=p
    for n in 'abc':     # exact conjugation symmetry
        for k in list(ub[n]):
            if k>0: ub[n][-k]=acb_poly([z.conjugate() for z in ub[n][k].coeffs()])
            if k==0: ub[n][0]=acb_poly([acb(z.real) for z in ub[n][0].coeffs()])
    ub['w']=acb_poly([acb(z.real) for z in ub['w'].coeffs()])
    w0=ub['w'].coeffs()[0].real; n=len(lab); pos={x:i for i,x in enumerate(lab)}
    Af=np.linalg.inv(Jfl(W[0],float(mid))); A=acb_mat([[acb(float(z.real),float(z.imag)) for z in r] for r in Af]); cn=[tot(up(A[i,j]) for i in range(n)) for j in range(n)]
    cs=lambda p:p.coeffs()
    # Y
    R=F(ub,E,K); dg=max(len(cs(p)) for p in R.values()); AF=A*acb_mat([[R[x][j] for j in range(dg)] for x in lab])
    Y=tot(up(AF[i,j]) for i in range(n) for j in range(dg))+tot(up(z)/(w0*abs(y[1])) for y,p in R.items() if y not in pos for z in cs(p))
    # Z, columns |k|<=2K by polarisation
    K2=2*K; cols=lab[:3]+[(m,k) for m in 'abc' for k in range(-K2,K2+1) if (k%2==0)==(m=='c')]
    one=acb_poly([1]); DFc=[]
    for (m,k) in cols:
        P=[]
        for sg in (1,-1):
            v={kk:(dict(vv) if isinstance(vv,dict) else vv) for kk,vv in ub.items()}
            if m in 'abc': v[m][k]=v[m].get(k,Z0)+sg*one
            else: v[m]=v[m]+sg*one
            P.append(F(v,E,K2))
        DFc.append({y:(P[0][y]-P[1][y])*acb(.5) for y in P[0]})
    dj=max(len(cs(p)) for c in DFc for p in c.values()); Zc=[arb(0)]*len(cols)
    for j in range(dj):
        AB=A*acb_mat([[c[x][j] for c in DFc] for x in lab])
        for ci,x in enumerate(cols):
            t=arb(0)
            for i in range(n): t+=up(AB[i,ci]-(1 if j==0 and lab[i]==x else 0))
            for y,p in DFc[ci].items():
                if y in pos or len(cs(p))<=j: continue
                t+=up(p[j]/(I*w0*y[1])-(1 if j==0 and y==x else 0))
            Zc[ci]+=t
    nm=lambda S:tot(up(z) for p in S.values() for z in cs(p)); na,nb,nc=nm(ub['a']),nm(ub['b']),nm(ub['c']); eh=q(hi)
    dw=tot(up(z) for z in cs(ub['w'])[1:])/w0; den=w0*(K+1)
    tl=[dw+(10*eh+1+eh**2+nb+nc)/den,dw+(10+eh+na)/den,dw+(BE*eh+na)/den]
    mx=lambda l:arb(max(float(z.abs_upper()) for z in l)*(1+1e-12)+1e-300)
    Z=mx(Zc+tl); assert all(z<=Z for z in Zc+tl)
    # second derivative: B(h,g) for each pair of components
    ck=[cn[pos[x]]*abs(x[1]) for x in lab[3:]]+[1/w0]; cb=[cn[pos[x]] for x in lab if x[0]=='b']+[1/den]; cc=[cn[pos[x]] for x in lab if x[0]=='c']+[1/den]
    l=ck+cb+cc+[2*cn[pos['l1',0]],2*BE*cn[pos['l2',0]],2*cn[pos['l2',0]]]; L=mx(l); assert all(z<=L for z in l)
    assert Z<1; r=arb(float((2*Y/(1-Z)).abs_upper())); assert Y+Z*r+L*r*r/2<r and Z+L*r<1
    assert w0-tot(up(z) for z in cs(ub['w'])[1:])-r>0
    b1=cs(ub['b'][1]); assert b1[0].abs_lower()-tot(up(z) for z in b1[1:])-r>0
    m2=sum((p*ub['c'][-k] for k,p in ub['c'].items()),Z0); P=11*ub['c'][0]-10*m2-1; Pr=arb_poly([z.real for z in cs(P)]); err=11*r+10*(2*nc*r+r*r)
    H=400; los=[];his=[]
    for i in range(H):
        s=arb(fmpq(2*i+1-H,H),arb(1.000001)/H); v=Pr(s); los.append((v-err).mid()-(v-err).rad()); his.append((v+err).mid()+(v+err).rad())
    print('eps [%.7f,%.7f] r>=%.6f Y=%.1e Z=%.3f L=%.1f R=%.1e  N-1 in [%.4e,%.4e]'%(lo,hi,1+1/float(hi)**2,float(Y.abs_upper()),float(Z),float(L),float(r),min(map(float,los)),max(map(float,his))),flush=True)
    if CHECKPOS: assert all(x>0 for x in los)
    return sol[order[-1]]
if __name__=='__main__':
    DESC=0; CHECKPOS=True
    u,e=start(); u=solve(u,e); print('start N-1',(11*u[3+2*len(odd)+len(evn)//2]-10*sum(u[3+2*len(odd):]*u[3+2*len(odd):][::-1])-1).real)
    es=[Fr(x) for x in ('0','1/40','1/20','7/100','9/100','11/100','127/1000','142/1000','156/1000','165/1000','1690/10000','1693/10000','16935/100000','169359/1000000')]
    while e>0.02: e-=0.02; u=solve(u,max(e,0))
    for lo,hi in zip(es,es[1:]): u=box(lo,hi,u)
    CHECKPOS=False; box('0.16936','0.16937',u)
    print('ALL BOXES OK; r >=',1+1/es[-1]**2,float(1+1/es[-1]**2))

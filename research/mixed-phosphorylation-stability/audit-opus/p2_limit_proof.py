"""Computer-assisted PROOF for the K_tot = infinity limit at the Theorem B data (Table 1 rates, P=2063/450, S=6029/225).
Limit system, y=(x3,x4,x5,x7,x9), x6=P-x7-x9, x8=S-sum(y), x1=0, x1*x2 = x3+100 x9:
  x3'=-x3+100x9, x4'=x3-x4, x5'=x4-100x5x6+x7, x7'=100x5x6-19/10 x7, x9'=3x8x6-101x9.
(1) a periodic orbit exists, and the linearised periodic problem (phase condition, free period) is boundedly invertible;
(2) the 3-dim system for (x7,x8,x9) driven by x5(t) has, linearised along it, no nonzero T-periodic solution.
Same estimates as p1_orbit_proof.py (see EXTENSION.md)."""
import sys,numpy as np
from fractions import Fraction as Q
from scipy.integrate import solve_ivp
from p1_orbit_proof import invQ,enc,encA,gam,mul,UP,EPS
P,S=Q(2063,450),Q(6029,225); D=5
XS=[Q(4),Q(4),Q(19*4,90),Q(40,9),Q(4,100)]
def lift(v): return dict(zip((3,4,5,7,9),v))|{6:-v[3]-v[4],8:-sum(v)}
def bil(v,w):
    V,W=lift(v),lift(w); p=100*(V[5]*W[6]+V[6]*W[5])/2; q=3*(V[8]*W[6]+V[6]*W[8])/2; return [Q(0),Q(0),-p,p,q]
def linear(v): return [-v[0]+100*v[4],v[0]-v[1],v[1]+v[3],-Q(19,10)*v[3],-101*v[4]]
x0={3:XS[0],4:XS[1],5:XS[2],7:XS[3],9:XS[4],6:P-XS[3]-XS[4],8:S-sum(XS)}
assert x0[6]==Q(1,10) and linear(XS)[0]==0 and linear(XS)[1]==0 and all(a==0 for a in [XS[1]+XS[3]-100*x0[5]*x0[6],100*x0[5]*x0[6]-Q(19,10)*XS[3],3*x0[8]*x0[6]-101*XS[4]])
def lin(v):  # derivative at the steady state
    V=lift(v); p=100*(V[5]*x0[6]+V[6]*x0[5]); q=3*(V[8]*x0[6]+V[6]*x0[8]); o=linear(v); return [o[0],o[1],o[2]-p,o[3]+p,o[4]+q]
xf=np.array([float(a) for a in XS])
def field(y):
    f=float(P)-y[3]-y[4]; g=float(S)-y.sum(); return np.array([-y[0]+100*y[4],y[0]-y[1],y[1]-100*y[2]*f+y[3],100*y[2]*f-1.9*y[3],3*g*f-101*y[4]])
def Jf(y):
    M=np.array([[float(a) for a in lin([Q(int(i==j)) for i in range(5)])] for j in range(5)]).T; h=y-xf
    return M+2*np.array([bilf(np.eye(5)[j],h) for j in range(5)]).T
def bilf(v,w):
    f1,f2=-v[3]-v[4],-w[3]-w[4]; p=50*(v[2]*f2+f1*w[2]); q=-1.5*(v.sum()*f2+f1*w.sum()); return np.array([0,0,-p,p,q])
def basis(M,om,scale):
    n=len(M); lam,W=np.linalg.eig(M); o=np.argsort(lam.real); lam=lam[o];W=W[:,o]; V=np.zeros((n,n)); lj=np.zeros(n); i=0
    while i<n:
        if abs(lam[i].imag)>1e-12: V[:,i]=W[:,i].real;V[:,i+1]=W[:,i].imag; V[:,i:i+2]/=max(abs(W[:,i])/scale); i+=2
        else: v=W[:,i].real; V[:,i]=v/max(abs(v)/scale); lj[i]=lam[i].real if abs(lam[i])>3*om else 0; i+=1
    VQ=[[Q(float(v)) for v in r] for r in V]; return VQ,invQ(VQ),V,lj
def assemble(Jm,Jr,om,b,s,N,Na,Nc,d):   # operator (phase row; i om n h_n - sum J_{n-m}h_m + do*i n b_n); b None: no phase/period
    o=0 if b is None else 1; C=o+d*(2*Nc+1); R_=o+d*(2*N+1); A=np.zeros((R_,C),complex);R=np.zeros((R_,C)); ix=lambda n:o+d*(n+N); jx=lambda m:o+d*(m+Nc)
    if o: A[0,jx(1)+s]=1;A[0,jx(-1)+s]=-1
    for n in range(-N,N+1):
        if o and abs(n)<=Na: A[ix(n):ix(n)+d,0]=1j*n*b[n+Na]; R[ix(n):ix(n)+d,0]=4*EPS*np.abs(n*b[n+Na])+1e-290
        for m in range(max(-Nc,n-Na),min(Nc,n+Na)+1): A[ix(n):ix(n)+d,jx(m):jx(m)+d]=-Jm[n-m+Na]; R[ix(n):ix(n)+d,jx(m):jx(m)+d]=Jr[n-m+Na]
        for j in range(d): A[ix(n)+j,jx(n)+j]+=1j*om*n; R[ix(n)+j,jx(n)+j]+=4*EPS*(abs(om*n)+abs(Jm[Na][j,j]))
    return A,R*UP
class Est:   # bounds on I - A*DF, for weights w (coordinates), wo (period)
    def __init__(s,Jm,Jr,om,b,ph,N,Na,d,lj):
        assert Na<=N; s.__dict__.update(N=N,Na=Na,d=d,lj=lj,om=om,o=0 if b is None else 1,Jm=Jm,Jr=Jr); o=s.o; s.Nc=N+Na
        A0,_=assemble(Jm,Jr,om,b,ph,N,Na,N,d); s.A=np.linalg.inv(A0)
        M,R=assemble(Jm,Jr,om,b,ph,N,Na,s.Nc,d); X,XR=mul(s.A,M,R)
        if o: X[0,0]-=1;XR[0,0]+=8*EPS
        for m in range(-N,N+1):
            for l in range(d): X[o+d*(m+N)+l,o+d*(m+s.Nc)+l]-=1; XR[o+d*(m+N)+l,o+d*(m+s.Nc)+l]+=8*EPS
        s.X=(np.abs(X)+XR)*UP; s.aA=np.abs(s.A)*UP; s.aJ=(np.abs(Jm)+Jr)*UP
        s.dg=np.abs(Jm[Na]-np.diag(lj))*UP+Jr[Na]+4*EPS*np.abs(np.diag(lj))
    def tden(s,n): return np.sqrt(s.lj**2+(s.om*n)**2)*(1-1e-12)
    def W(s,w,wo): return np.r_[[wo]*s.o,np.tile(w,2*s.N+1)]
    def Z(s,w,wo):
        c=s.W(w,wo)@s.X; d,o,N,Na=s.d,s.o,s.N,s.Na
        for m in range(-s.Nc,s.Nc+1):
            for n in range(m-Na,m+Na+1):
                if abs(n)>N: c[o+d*(m+s.Nc):o+d*(m+s.Nc)+d]+=(w/s.tden(n))@(s.dg if n==m else s.aJ[n-m+Na])
        z=(c[o:].reshape(-1,d)/w).max(); 
        if o: z=max(z,c[0]/wo)
        return max(z,(((w/s.tden(N+1))@(s.aJ.sum(0)-s.aJ[Na]+s.dg))/w).max())*UP
    def al(s,w,wo):   # norm of A e_{n,j} (sup over n); norm of A (i n .)
        cA=(s.W(w,wo)@s.aA)[s.o:].reshape(-1,s.d); nn=np.abs(np.arange(-s.N,s.N+1))
        return np.maximum(cA.max(0),w/s.tden(s.N+1))*UP, max((cA*nn[:,None]/w).max(),1/(s.om*(1-1e-12)))*UP
def tune(f,n):
    p=np.zeros(n);best=f(p);st=2.
    while st>.2:
        imp=False
        for i in range(n):
            for sg in (1,-1):
                q=p.copy();q[i]+=sg*st;m=f(q)
                if m<best-1e-3: best,p,imp=m,q,True
        if not imp: st/=2
    return p
def main(N,Na):
    # initial guess by simulation (untrusted)
    y=xf*np.array([1,1.2,1,1,1]); s=solve_ivp(lambda t,y:field(y),(0,400),y,method='LSODA',rtol=1e-11,atol=1e-13,dense_output=True)
    e=lambda t,y:y[2]-xf[2]; e.direction=1; s2=solve_ivp(lambda t,y:field(y),(0,20),s.y[:,-1],method='LSODA',rtol=1e-12,atol=1e-14,events=e,dense_output=True)
    T=np.diff(s2.t_events[0])[0]; t0=s2.t_events[0][0]; M=256; Y=s2.sol(t0+np.arange(M)*T/M).T; om=2*np.pi/T; print('simulated period',T,'x5 range',Y[:,2].min(),Y[:,2].max())
    c=np.fft.fft(Y-xf,axis=0)/M; a={n:c[n%M] for n in range(-Na,Na+1)}
    VQ,Vi,V,lj=basis(Jf(xf+a[0].real),om,xf); app=lambda v:[sum(Vi[i][j]*v[j] for j in range(D)) for i in range(D)]; col=lambda j:[VQ[i][j] for i in range(D)]
    Lm,Lr=encA(list(zip(*[app(lin(col(j))) for j in range(D)]))); Qm=np.zeros((D,)*3);Qr=np.zeros((D,)*3)
    for l in range(D):
        for m in range(D):
            v=app(bil(col(l),col(m)))
            for j in range(D): Qm[j,l,m],Qr[j,l,m]=enc(v[j])
    Vf=np.array([[float(v) for v in r] for r in Vi]); b=np.array([Vf@a[n] for n in range(-Na,Na+1)]); ph=int(np.argmax(abs(b[Na+1]))); th=np.angle(b[Na+1][ph]); b=b*np.exp(-1j*th*np.arange(-Na,Na+1))[:,None]
    sym=lambda b:(b+np.conj(b[::-1]))/2; b=sym(b)
    def Jk(b):
        m=2*np.einsum('jlm,km->kjl',Qm,b); r=2*np.einsum('jlm,km->kjl',Qr+gam(6)*np.abs(Qm),np.abs(b))*UP+1e-290; m[Na]+=Lm; r[Na]+=(Lr+4*EPS*(np.abs(m[Na])+np.abs(Lm)))*UP; return m,r
    def res(b,om):
        F=np.zeros((4*Na+1,D),complex);R=np.zeros((4*Na+1,D)); bb=np.einsum('jlm,km->kjl',Qm,b); ab=np.einsum('jlm,km->kjl',np.abs(Qm)*gam(6)+Qr,np.abs(b)); abb=np.einsum('jlm,km->kjl',np.abs(Qm),np.abs(b))
        for n in range(-2*Na,2*Na+1):
            ks=range(max(-Na,n-Na),min(Na,n+Na)+1)
            for k in ks: F[n+2*Na]-=bb[k+Na]@b[n-k+Na]; R[n+2*Na]+=ab[k+Na]@np.abs(b[n-k+Na])+gam(10+len(ks))*(abb[k+Na]@np.abs(b[n-k+Na]))
            if abs(n)<=Na: F[n+2*Na]+=1j*om*n*b[n+Na]-Lm@b[n+Na]; R[n+2*Na]+=Lr@np.abs(b[n+Na])+gam(12+len(ks))*(np.abs(Lm)@np.abs(b[n+Na])+abs(om*n)*np.abs(b[n+Na]))
        return F,(R+gam(4*Na)*np.abs(F))*UP+1e-290
    def vec(F): 
        g=np.zeros((2*N+1,D),F.dtype); k=min(N,2*Na); g[N-k:N+k+1]=F[2*Na-k:2*Na+k+1]; return np.r_[0,g.ravel()]
    for _ in range(8):
        F,_r=res(b,om); g=vec(F); g[0]=(b[Na+1]-b[Na-1])[ph]; m,r=Jk(b); d=np.linalg.solve(assemble(m,r,om,b,ph,N,Na,N,D)[0],g); om=float((om-d[0]).real); b=sym(b-d[1:].reshape(-1,D)[N-Na:N+Na+1])
        if abs(d).max()<1e-14: break
    b[Na+1][ph]=b[Na+1][ph].real; b[Na-1][ph]=b[Na+1][ph]
    F,FR=res(b,om); m,r=Jk(b); E=Est(m,r,om,b,ph,N,Na,D,lj); g=vec(F); g[0]=(b[Na+1]-b[Na-1])[ph]; assert abs(g[0])==0
    Ag,Ar=mul(E.A,g[:,None],vec(FR)[:,None]); Ag=((np.abs(Ag)+Ar)*UP)[:,0]
    def bd(p):
        w,wo=np.exp(p[:D]),np.exp(p[D]); y=E.W(w,wo)@Ag
        for n in range(N+1,2*Na+1):
            for sg in (1,-1): y+=w@((np.abs(F[sg*n+2*Na])+FR[sg*n+2*Na])/E.tden(n))
        al,dn=E.al(w,wo); aQ=np.einsum('j,jlm->lm',al,np.abs(Qm)*UP+Qr)*2/np.outer(w,w); return y*UP,E.Z(w,wo),max(aQ.max(),dn/wo)*UP
    def mer(p): y,z,z2=bd(p); return np.log(y*z2)-2*np.log(max(1-z,1e-3))+50*max(z-.9,0)
    p=tune(mer,D+1); y,z,z2=bd(p); print('N,Na',N,Na,'Y=%.3e Z=%.4f Z2=%.3e'%(y,z,z2))
    if z>=1 or 2*y*z2>=(1-z)**2*(1-1e-6): print('NOT PROVED'); return False
    r=2*y/(1-z)*(1+1e-6); assert y+z*r+z2*r*r/2*UP<r and z+z2*r*UP<1; w,wo=np.exp(p[:D]),np.exp(p[D]); do=r/wo*UP
    print('PROVED (1): periodic orbit of the limit system, r=%.2e, omega=%.10f +- %.1e, period %.8f; linearised problem invertible (Z+Z2 r=%.4f<1)'%(r,om,do,2*np.pi/om,z+z2*r))
    names=(3,4,5,7,9,6,8); LV=[lift(col(j)) for j in range(D)]; L9=np.array([[float(LV[j][i]) for j in range(D)] for i in names]); co=b@L9.T; rad=r*(np.abs(L9)/w).max(1)*UP+1e-12*np.abs(co).sum(0)
    cen=np.array([float(x0[i]) for i in names])+co[Na].real; dev=np.abs(co).sum(0)-np.abs(co[Na]); lo,hi=(cen-dev-rad)*1.,(cen+dev+rad)*1.; lo-=1e-12*cen;hi+=1e-12*cen
    tt=np.linspace(0,2*np.pi,4001); x=np.real(np.exp(1j*np.outer(tt,np.arange(-Na,Na+1)))@co)+np.array([float(x0[i]) for i in names])
    xmin=lo.copy()
    # sharper lower bound on a grid with derivative bound
    der=(np.abs(co)*np.abs(np.arange(-Na,Na+1))[:,None]).sum(0); g_=x.min(0)-der*np.pi/4000*UP-rad-1e-9; xmin=np.maximum(lo,g_); assert (xmin>0).all(),xmin
    for i,n in enumerate(names): print('  x%d >= %.5g proved; numerically in [%.6g, %.6g]'%(n,xmin[i],x[:,i].min(),x[:,i].max()))
    assert 2*abs(co[Na+1][2])>2*rad[2]; print('  nonconstant, x5 first harmonic nonzero; all of x3..x9 positive: PROVED')
    # ---- (2) driven subsystem h=(e,l,g)=(dx7,dx9,dx8): e'=100(d*phi)-1.9e, l'=3(phi g+f dg)-101l, dg'=.9e-3(phi g+f dg)+l, phi=-e-l
    def At(d,f,g): return np.array([[-100*d-1.9,-100*d,0*d],[-3*g,-3*g-101,3*f],[.9+3*g,3*g+1,-3*f]])
    full=co.copy(); full[Na]+=np.array([float(x0[i]) for i in names]); d_,f_,g_=full[:,2],full[:,5],full[:,6]; C=[np.zeros((3,3),complex) for _ in range(2*Na+1)]
    C=np.zeros((2*Na+1,3,3),complex); C[:,0,0]=C[:,0,1]=-100*d_; C[:,1,0]=C[:,1,1]=-3*g_; C[:,1,2]=3*f_; C[:,2,0]=C[:,2,1]=3*g_; C[:,2,2]=-3*f_; C[Na]+=np.array([[-1.9,0,0],[0,-101,0],[.9,1,0]])
    CR=np.abs(C)*1e-13+1e-290; CR[Na]+=1e-13*101
    VQ2,Vi2,V2,lj2=basis(C[Na].real,om,np.array([4.,.04,5.])); A2=np.array([[float(v) for v in r_] for r_ in Vi2])
    J=np.einsum('ij,kjl,lm->kim',A2,C,V2); JR=(np.einsum('ij,kjl,lm->kim',np.abs(A2),CR+gam(8)*np.abs(C),np.abs(V2)))*UP
    # change of coefficients between numerical and true orbit: total l1 mass
    dC=np.array([[100*rad[2],100*rad[2],0],[3*rad[6],3*rad[6],3*rad[5]],[3*rad[6],3*rad[6],3*rad[5]]])*UP; dJ=np.abs(A2)@dC@np.abs(V2)*UP*UP
    E2=Est(J,JR,om,None,0,N,Na,3,lj2)
    def z2f(p,full=False):
        w=np.exp(p); al,dn=E2.al(w,1); z=E2.Z(w,1); ex=((al@dJ)/w).max()+dn*do; return (z,ex) if full else z+ex
    p=tune(z2f,3); z,ex=z2f(p,True); print('driven subsystem: Z=%.4f, orbit-uncertainty %.2e'%(z,ex)); ok=(z+ex)*UP<1
    print('PROVED (2): the driven linearisation has no nonzero T-periodic solution' if ok else 'NOT PROVED (2)'); return ok
if __name__=='__main__':
    for N,Na in ((30,20),(50,30),(80,45),(120,60)):
        if main(N,Na): break

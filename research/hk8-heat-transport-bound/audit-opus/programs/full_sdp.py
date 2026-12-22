#!/usr/bin/env python3
"""Referee's independent solve: min U over ALL 44 nonconstant coefficients of a quadratic V (no symmetry, no block form),
S = U - Phi - f.grad V having zero cubic part and PSD 9x9 Gram matrix. Own log-barrier Newton method (numpy).
Compared with (i) quartic root formula, (ii) parametric formula, (iii) direct minimisation of paper's (D.6), (iv) (D.1)/(49)."""
import numpy as np, itertools, sys
from scipy.optimize import minimize, brentq
from scipy.linalg import null_space
np.seterr(all='ignore')
n=8
def ode(k,s,R):
    """Transcribed by the referee from arXiv v2 p.6 eq (10): L (8x8), N[i] symmetric 8x8; order p11 p01 p12 t11 t02 t12 p03 t04."""
    a,b=k*k+1,k*k+4; L=np.zeros((8,8)); N=np.zeros((8,8,8))
    def q(i,j,l,c): N[i,j,l]+=c/2; N[i,l,j]+=c/2
    L[0,0]=-s*a; L[0,3]=s*k/a; q(0,1,2,k/2*(k*k+3)/a); q(0,2,6,-1.5*k*(k*k-5)/a)
    L[1,1]=-s; q(1,0,2,-.75*k)
    L[2,2]=-s*b; L[2,5]=-s*k/b; q(2,0,1,-.5*k**3/b); q(2,0,6,1.5*k*(k*k-8)/b)
    L[3,3]=-a; L[3,0]=R*k; q(3,0,4,-k); q(3,1,5,-k/2); q(3,5,6,1.5*k)
    L[4,4]=-4; q(4,0,3,k/2)
    L[5,5]=-b; L[5,2]=-R*k; q(5,1,3,k/2); q(5,6,3,-1.5*k); q(5,2,7,2*k)
    L[6,6]=-9*s; q(6,0,2,k/4)
    L[7,7]=-16; q(7,2,5,-k)
    return L,N
def sdp(k,s,R,tol=1e-9):
    L,N=ode(k,s,R); x=k*k; a,b=x+1,x+4
    # state scaling x_i = d_i y_i  (natural sizes)
    p=np.sqrt(8*R)
    d=np.array([p/a,p/a,p/b,p*a/k,R,p*b/k,p/(20*a),R/2])
    L=L*d[None,:]/d[:,None]; N=N*d[None,:,None]*d[None,None,:]/d[:,None,None]
    ph=np.zeros(8); ph[4]=2*d[4]/R; ph[7]=4*d[7]/R
    mons=[(i,) for i in range(8)]+[(i,j) for i in range(8) for j in range(i,8)]
    trip=list(itertools.combinations_with_replacement(range(8),3)); ti={t:i for i,t in enumerate(trip)}
    C=np.zeros((len(trip),44)); G=np.zeros((44,9,9))
    for c,m in enumerate(mons):
        if len(m)==1:
            G[c,0,1:]-=L[m[0]]/2; G[c,1:,0]-=L[m[0]]/2; G[c,1:,1:]-=N[m[0]]
        else:
            P=np.zeros((8,8)); P[m[0],m[1]]+=.5; P[m[1],m[0]]+=.5   # V=y'Py, grad=2Py
            M=2*P@L; G[c,1:,1:]-=(M+M.T)/2
            T=2*np.einsum('ij,jkl->ikl',P,N)
            for i,j,l in itertools.product(range(8),repeat=3): C[ti[tuple(sorted((i,j,l)))],c]+=T[i,j,l]
    # column scaling for conditioning
    cs=1/np.maximum(np.abs(G).max((1,2)),1e-300); G*=cs[:,None,None]; C*=cs
    rs=np.abs(C).max(1); C=C[rs>0]/rs[rs>0][:,None]
    Z=null_space(C,rcond=1e-11); dim=Z.shape[1]
    B=np.einsum('ca,cij->aij',Z,G); B/=np.sqrt((B**2).sum((1,2)))[:,None,None]
    E=np.zeros((9,9)); E[0,0]=1; F0=np.zeros((9,9)); F0[0,0]=-1; F0[0,1:]=-ph/2; F0[1:,0]=-ph/2
    A=np.concatenate([E[None],B])        # variables (U, z)
    def newton(F0,A,y,c,t,stop=None):
        for it in range(200):
            F=F0+np.einsum('a,aij->ij',y,A); W=np.linalg.inv(F); W=(W+W.T)/2
            WA=np.einsum('ij,ajk->aik',W,A); g=t*c-np.einsum('aii->a',WA); H=np.einsum('aij,bji->ab',WA,WA)
            D=1/np.sqrt(np.diag(H)); st=-D*np.linalg.lstsq(H*D[:,None]*D[None],D*g,rcond=1e-15)[0]
            dec=-g@st; al=1 if dec<.05 else 1/(1+np.sqrt(max(dec,0)))
            while True:
                yy=y+al*st
                try: np.linalg.cholesky(F0+np.einsum('a,aij->ij',yy,A)); break
                except np.linalg.LinAlgError: al/=2
                if al<1e-14: return y
            y=yy
            if stop and stop(y): return y
            if dec<1e-9: break
        return y
    # phase I: minimise sl with F + sl I >0, box |z| via fixed U=50 and trace bound
    big=1e4; A1=np.zeros((dim+1,9+1,9+1)); A1[0,:9,:9]=np.eye(9); A1[1:,:9,:9]=B
    A1[1:,9,9]=-np.einsum('aii->a',B); F1=np.zeros((10,10)); F1[:9,:9]=F0+50*E; F1[9,9]=big
    y=np.zeros(dim+1); y[0]=100; c=np.zeros(dim+1); c[0]=1; t=1e-2
    while y[0]>=-1e-9 and t<1e13: y=newton(F1,A1,y,c,t,lambda y:y[0]<-1e-6); t*=5
    if y[0]>=0: return None
    y=np.concatenate([[50],y[1:]]); c=np.zeros(dim+1); c[0]=1; t=1.
    while 9/t>tol: y=newton(F0,A,y,c,t); t*=4
    t/=4
    F=F0+np.einsum('a,aij->ij',y,A); X=np.linalg.inv(F)/t; X/=X[0,0]
    res=np.abs(np.einsum('aij,ji->a',B,X)).max()      # dual feasibility residual
    low=-(np.sum(F0*X))                                # dual value  (U>= -<F0,X>)
    return y[0],low,res,dim
def par(k): x=k*k; return (x+1)**3/x,(x+4)**3/x
def closed(k,R):
    x=k*k; L1,L2=par(k); r=np.sqrt((5*x-4)/(5*x+11)); h=np.sqrt(L2/L1); l=L1/R
    q=lambda m:((l*h*(h+2*r-r*r*h)-2)*m**4+2*(l*(r*r+2*r*h-h*h)-2*r*r)*m**3+(2*(1-r**4)-l*(h-r)*(r**3+3*r*r*h+3*r+h))*m*m
        +2*r*r*(2-l*(h*h+2*r*h-r*r))*m+r*r*(2*r*r-l*(r*r+2*r*h-1)))
    m=brentq(q,0,1,xtol=1e-15); u=r*(r+m*h)/(r*r+m); v=(r+m*h)/(h*(r*r+m))
    Rm=L1*((1+2*m-m*m)*h*h*v*(2-v)-(m*m+2*m-1)*u*(2-u))/(2*(1-m*m))
    return 1+2*(1+m)**2*(1-l*u*(2-u))/(1+2*m-m*m), m, Rm
def Rp(k):
    x=k*k; L1,L2=par(k); return -15/(2*(5*x-4))*L1+np.sqrt((11+5*x)/(5*x-4)*L1*L2)
def D1(k,R): L1,L2=par(k); return 3-2*L1/R+(L1-L2+np.sqrt((L2-L1)**2+4*(R-np.sqrt(L1*L2))**2))/R
def b49(k,R): L1,L2=par(k); return 3-2*L1/R+(L1-L2+np.sqrt(2)*np.hypot(R-L1,R-L2))/R
def reduced(k,s,R):
    x=k*k; a,b=x+1,x+4; mu=(5*x-4)*a/((5*x+11)*b)
    def U(z):   # c8=e^z0/R^2, c5 = e^z1 * b L2 c8/s
        c8=np.exp(z[0])/R**2; c5=np.exp(z[1])*b*par(k)[1]*c8/s
        return 1+((8*R*c8+1/R+8*s*mu/a*c5-16*a/k*np.sqrt(s*mu*c5*c8))**2+(8*R*c8+1/R+8*s/b*c5-16*b/k*np.sqrt(s*c5*c8))**2)/(16*c8)
    return min(minimize(U,[p,q],method='Nelder-Mead',options=dict(xatol=1e-12,fatol=1e-15,maxiter=20000,maxfev=20000)).fun for p in(-3,0) for q in(-1.5,-.2))
if __name__=='__main__':
    print('REGIME 4'); worst=0
    P=[(1.05,1.02,10),(1.05,3,.1),(1.2,1.3,1),(1.37,1.5,7),(1.6,1.01,.3),(1.7,2.2,50),(2,147/Rp(2),1),(2.5,1.8,10),(3,1.1,.7),(3,20,4),(4,2.5,.05),(1.01,1.5,3),(6,4,2),(1.9,300,10)]
    for k,f,s in P:
        R=f*Rp(k); c,m,Rm=closed(k,R); o=sdp(k,s,R); rd=reduced(k,s,R)
        print(f'k={k} R={R:.5f} s={s}: SDP {o[0]:.9f} dual {o[1]:.9f} (res {o[2]:.0e}, dim {o[3]}) closed {c:.9f} m={m:.6f} R(m)/R-1={Rm/R-1:.0e} (D.6)min {rd:.9f} (D.1) {D1(k,R):.6f}',flush=True)
        worst=max(worst,abs(o[0]-c),abs(rd-c))
    print('worst',worst)
    print('REGIME 3')
    for k,f,s in [(.1,1.5,1),(.3,1.05,10),(.5**.5,3,.2),(.85,1.2,5),(.95,8,1),(1.0,2,1)]:
        L1,L2=par(k); R=f*(L1+L2)/2; o=sdp(k,s,R); print(f'k={k:.4f} R={R:.4f} s={s}: SDP {o[0]:.9f} (49) {b49(k,R):.9f}',flush=True)
    print('REGIMES 1,2')
    for k,f,s in [(.7,.5,1),(2,.7,3),(2,.98,3),(3,1.0,1),(.7,2,1),(2,1.2,.5),(3,1.5,5)]:
        R=f*par(k)[0]; o=sdp(k,s,R); print(f'k={k} R/L1={f} (R\'/L1={(Rp(k) if k>1.0032 else sum(par(k))/2)/par(k)[0]:.3f}) s={s}: SDP',o and o[0],'expected',max(1,3-2/f),flush=True)

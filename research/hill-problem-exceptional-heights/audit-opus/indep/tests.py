"""Independent float64 computation of the 15 base tests (base proof eqs (5)-(12)).
Integrates (5) in phi with first and second epsilon-sensitivities (DOP853), then forms
M=-R F^-1 R F, N=F M F^-1 and the tests directly from the base definitions
(K_s from (11) directly, NOT via the RWDH factorisation)."""
import numpy as np
from scipy.integrate import solve_ivp
L=np.array([[0.,-1.],[1.,0.]]); I2=np.eye(2); Z2=np.zeros((2,2))
D0=np.diag([9.,-3.])
N0=np.block([[Z2,I2],[-I2,Z2]])
Rm=np.diag([1.,-1.,-1.,1.])
J=np.block([[Z2,I2],[-I2,Z2]])
def gens(phi,eps):
    m=np.cos(phi); m2=m*m; f=m2+m2*m2
    D1=I2+m2*m2*D0
    N1=np.block([[-2*m2*L,Z2],[Z2,-2*m2*L]])
    N2=np.block([[Z2,Z2],[D1,Z2]])
    e=eps[:,None,None]
    s2=1+e*e*f
    q=s2**-0.5; q1=-e*f*s2**-1.5; q2=-f*s2**-1.5+3*e*e*f*f*s2**-2.5
    N=N0+e*N1+e*e*N2; Np=N1+2*e*N2; Npp=2*N2
    return q*N, q1*N+q*Np, q2*N+2*q1*Np+q*Npp
def rhs(phi,y,eps):
    n=len(eps); Y=y.reshape(3,n,4,4)
    G,G1,G2=gens(phi,eps)
    P,P1,P2=Y
    return np.stack([G@P, G1@P+G@P1, G2@P+2*G1@P1+G@P2]).ravel()
def transfer(eps,rtol=1e-13,atol=1e-15,end=np.pi/2):
    eps=np.asarray(eps,float); n=len(eps)
    y0=np.zeros((3,n,4,4)); y0[0]=np.eye(4)
    sol=solve_ivp(rhs,(0,end),y0.ravel(),method='DOP853',rtol=rtol,atol=atol,args=(eps,))
    assert sol.success
    return sol.y[:,-1].reshape(3,n,4,4)
def sinv(F): return -J@np.swapaxes(F,-1,-2)@J
def tests(h,rtol=1e-13,return_raw=False):
    h=np.asarray(h,float); eps=h**1.5/np.sqrt(2)
    F,F1,F2=transfer(eps,rtol=rtol)
    Fi=sinv(F); Fi1=-Fi@F1@Fi; Fi2=-Fi@F2@Fi+2*Fi@F1@Fi@F1@Fi
    G=Rm@Fi@Rm; G1=Rm@Fi1@Rm; G2=Rm@Fi2@Rm
    M=-G@F; M1=-(G1@F+G@F1); M2=-(G2@F+2*G1@F1+G@F2)
    Nn=F@M@Fi
    p=[0,3]
    def tr_det(A):
        a,b,c,d=A[:,0,0],A[:,0,3],A[:,3,0],A[:,3,3]
        return a+d, a*d-b*c
    a1,a0=tr_det(M)
    a,b,c,d=M[:,0,0],M[:,0,3],M[:,3,0],M[:,3,3]
    a_,b_,c_,d_=M1[:,0,0],M1[:,0,3],M1[:,3,0],M1[:,3,3]
    A_,B_,C_,D_=M2[:,0,0],M2[:,0,3],M2[:,3,0],M2[:,3,3]
    a1p=a_+d_; a0p=a_*d+a*d_-b_*c-b*c_
    a1pp=A_+D_; a0pp=A_*d+2*a_*d_+a*D_-(B_*c+2*b_*c_+b*C_)
    Pq=lambda X: X*X-a1*X+a0
    Delta=a1*a1-4*a0; P1=Pq(1.); Pm1=Pq(-1.)
    off=[M[:,0,3],M[:,1,2],Nn[:,0,3],Nn[:,1,2]]
    slopes=[]
    for U,ts in ((M,(2*eps,-2*eps)),(Nn,(0*eps,))):
        for (i,j) in ((0,3),(1,2)):
            for t in ts: slopes.append(Pq(U[:,i,i]+t*U[:,i,j]))
    # order: S+(0,3),S-(0,3),S+(1,2),S-(1,2),SC(0,3),SC(1,2)
    Dl=a1p**2*a0-a1p*a0p*a1+a0p**2
    Bs=a1p**2*(a1**2-2*a0-2*a0**2)-2*a1p*a0p*(a1-a1*a0)+a0p**2*(2-a1**2+2*a0)
    # derivative of Bs
    Bsp=(2*a1p*a1pp*(a1**2-2*a0-2*a0**2)+a1p**2*(2*a1*a1p-2*a0p-4*a0*a0p)
         -2*(a1pp*a0p+a1p*a0pp)*(a1-a1*a0)-2*a1p*a0p*(a1p-a1p*a0-a1*a0p)
         +2*a0p*a0pp*(2-a1**2+2*a0)+a0p**2*(-2*a1*a1p+2*a0p))
    Dlp=(2*a1p*a1pp*a0+a1p**2*a0p-(a1pp*a0p+a1p*a0pp)*a1-a1p*a0p*a1p+2*a0p*a0pp)
    PP=P1*Pm1; PPp=(-a1p+a0p)*Pm1+P1*(a1p+a0p)
    Cs=Dl**2*PP; Csp=2*Dl*Dlp*PP+Dl**2*PPp
    Ks=2*Bs*Bsp*Cs-Bs**2*Csp
    T=np.array([Delta,P1,Pm1,*off,*slopes,Dl,Ks])
    if return_raw: return T,dict(M=M,N=Nn,F=F,a1=a1,a0=a0,a1p=a1p,a0p=a0p,a1pp=a1pp,a0pp=a0pp,eps=eps)
    return T
NAMES=['Delta','P(1)','P(-1)','M03','M12','N03','N12','S+03','S-03','S+12','S-12','SC03','SC12','D_l','K_s']

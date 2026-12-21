"""Better-conditioned float evaluation: tests via block quantities b,g,m,j,c (f=1, x=eps),
and K_s via the algebraic identity K_s = 4 R W D H (re-derived by hand in AUDIT.md)."""
import numpy as np
from tests import transfer,sinv,Rm
def quantities(h,rtol=1e-13):
    h=np.asarray(h,float); eps=h**1.5/np.sqrt(2)
    F,F1,F2=transfer(eps,rtol=rtol)
    Fi=sinv(F); Fi1=-Fi@F1@Fi; Fi2=-Fi@F2@Fi+2*Fi@F1@Fi@F1@Fi
    G=Rm@Fi@Rm; G1=Rm@Fi1@Rm; G2=Rm@Fi2@Rm
    Ms=[-G@F, -(G1@F+G@F1), -(G2@F+2*G1@F1+G@F2)]
    Nn=F@Ms[0]@Fi
    E=lambda k,i,j: Ms[k][:,i,j]
    a=[E(k,0,0) for k in range(3)]; d=[E(k,3,3) for k in range(3)]
    m=[E(k,0,3) for k in range(3)]; j=[E(k,3,0) for k in range(3)]
    b=[(x+y)/2 for x,y in zip(a,d)]; g=[(x-y)/2 for x,y in zip(a,d)]
    c0=g[0]**2+m[0]*j[0]; c1=2*g[0]*g[1]+m[1]*j[0]+m[0]*j[1]
    c2=2*g[1]**2+2*g[0]*g[2]+m[2]*j[0]+2*m[1]*j[1]+m[0]*j[2]
    c=[c0,c1,c2]
    L=c[1]; Lp=c[2]; T=2*b[1]; Tp=2*b[2]
    D=L*L-c[0]*T*T
    U=1-b[0]**2-c[0]; Up=-2*b[0]*b[1]-c[1]; V=2*b[0]; Vp=2*b[1]
    plus=(1-b[0])**2-c[0]; minus=(1+b[0])**2-c[0]
    A=L*L+c[0]*T*T; Bq=2*L*T
    R=A*U+Bq*V*c[0]; W=A*V+Bq*U
    br=lambda X,Xp,Y,Yp: 2*c[0]*(X*Yp-Xp*Y)+c[1]*X*Y
    Hh=2*br(L,Lp,T,Tp)*plus*minus+D*br(U,Up,V,Vp)
    r=2*eps
    jp=m[0]*r*r+2*g[0]*r-j[0]; jm=m[0]*r*r-2*g[0]*r-j[0]
    k=Nn[:,3,0]; n=Nn[:,0,3]
    return dict(h=h,c=c0,plus=plus,minus=minus,m=m[0],n=n,jp=jp,jm=jm,k=k,D=D,R=R,W=W,H=Hh,b=b[0])

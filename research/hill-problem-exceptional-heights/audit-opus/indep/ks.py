"""Independent check of base eq (5): integrate the RAW KS Hamiltonian K (base sec 2) and its
variational equations in regularised time s, from apex P to collision C, undo the common phase,
and compare the (b,c) block with Psi(pi/2) from (5)."""
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp
from tests import transfer
ar,ai,br,bi,vr,vi,cr,ci,G=sp.symbols('ar ai br bi vr vi cr ci G',real=True)
q=[ar,ai,br,bi]; p=[vr,vi,cr,ci]
r=ar**2+ai**2+br**2+bi**2
x=2*(ar*br+ai*bi)
ell=(br*ci-bi*cr)-(ar*vi-ai*vr)
K=sp.Rational(1,2)*sum(t**2 for t in p)-1+G*r/2+r*(r**2-3*x**2)/2-r*ell
z=q+p
f=[sp.diff(K,t) for t in p]+[-sp.diff(K,t) for t in q]
Jac=sp.Matrix(f).jacobian(z)
fn=sp.lambdify((z,G),f,'numpy'); jn=sp.lambdify((z,G),Jac,'numpy'); Kn=sp.lambdify((z,G),K,'numpy'); rn=sp.lambdify((z,),r,'numpy')
def ks_transfer(h):
    Gam=2/h-h*h; kap=np.sqrt(h/2)
    z0=np.zeros(8); z0[0]=np.sqrt(h)
    def rhs(s,y):
        zz=y[:8]; th=y[8]; Phi=y[9:].reshape(8,8)
        return np.concatenate([np.array(fn(zz,Gam),float),[rn(zz)],(np.array(jn(zz,Gam),float)@Phi).ravel()])
    def ev(s,y):
        th=y[8]; return y[0]*np.cos(th)+y[1]*np.sin(th)
    ev.terminal=True; ev.direction=-1
    y0=np.concatenate([z0,[0.],np.eye(8).ravel()])
    sol=solve_ivp(rhs,(0,50),y0,method='DOP853',rtol=1e-13,atol=1e-15,events=ev)
    y=sol.y_events[0][0]; th=y[8]; Phi=y[9:].reshape(8,8)
    assert abs(Kn(z0,Gam))<1e-14
    # (b,c) block in coordinates X=(Re b,Im b,kap Re c,kap Im c); rows/cols 2,3,6,7
    idx=[2,3,6,7]; S=np.diag([1,1,kap,kap]); Si=np.diag([1,1,1/kap,1/kap])
    B=Phi[np.ix_(idx,idx)]
    # undo phase e^{i th}: rotate (re,im) pairs by -th
    c,s_=np.cos(th),np.sin(th); Rot=np.array([[c,s_],[-s_,c]])
    Rb=np.block([[Rot,np.zeros((2,2))],[np.zeros((2,2)),Rot]])
    # decoupling check: (b,c) rows vs (a,v) cols
    cpl=np.abs(Phi[np.ix_(idx,[0,1,4,5])]).max()
    return S@Rb@B@Si, cpl, sol.t_events[0][0]
if __name__=='__main__':
    for h in [0.3,0.7,1.0,1.3,2.0,3.0,4.0]:
        Fk,cpl,sc=ks_transfer(h)
        F=transfer([h**1.5/np.sqrt(2)])[0][0]
        print(f"h={h}: max|F_KS-F_(5)|={np.abs(Fk-F).max():.2e} rel={np.abs(Fk-F).max()/np.abs(F).max():.2e} coupling={cpl:.1e} s_c={sc:.6f}")

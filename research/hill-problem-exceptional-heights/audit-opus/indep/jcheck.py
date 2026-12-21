"""Check the collision-layer generator J of proof.md against a direct integration of the
chart-2 transfer equation (derived independently from base (5)) on the inner segment."""
import numpy as np
from scipy.integrate import solve_ivp
L0=np.array([[0.,-1.],[1.,0.]]); I2=np.eye(2); Z2=np.zeros((2,2)); D0=np.diag([9.,-3.])
g=1/32
def chart2(phi,y,t):
    m=np.cos(phi); m2=m*m
    G=np.block([[-2*m2*L0,I2],[(1-t)*I2+m2*m2*D0,-2*m2*L0]])/np.sqrt(t+m2+m2*m2)
    return (G@y.reshape(4,4)).ravel()
def Jgen(s,y,w):
    X=np.exp(s); Y=w/X; al=g*w; t=al*(1-al); k0=np.sqrt(1-t)
    M2=g*X*(1-Y)**2/4; A=np.sqrt(1-al+al*M2-M2*M2); E=(1-k0/A)/2
    c=M2*M2/(4*k0*A)
    J=np.block([[E*I2,Z2],[Z2,-E*I2]])+M2/A*np.block([[L0,Z2],[Z2,L0]])+c*np.block([[-D0,-X*D0],[D0/X,D0]])
    return (J@y.reshape(4,4)).ravel()
def zmap(m0,al,k0):
    v=(m0+np.sqrt(m0*m0+al))**2; X=v/g
    P=np.block([[I2/2,I2/(2*k0)],[I2/(2*X),-I2/(2*k0*X)]])
    return np.sqrt(v)*P
for w in [1e-2,1e-3,1e-5]:
    al=g*w; t=al*(1-al); k0=np.sqrt(1-t)
    m0s=np.sqrt(g)/2*(1-w); phis=np.arccos(m0s)
    T=solve_ivp(chart2,(phis,np.pi/2),np.eye(4).ravel(),method='DOP853',rtol=1e-12,atol=1e-14,args=(t,)).y[:,-1].reshape(4,4)
    Phi=zmap(0.0,al,k0)@T@np.linalg.inv(zmap(m0s,al,k0))
    S=solve_ivp(Jgen,(0,np.log(w)),np.eye(4).ravel(),method='DOP853',rtol=1e-12,atol=1e-14,args=(w,)).y[:,-1].reshape(4,4)
    print('w=%g  max|Phi_direct - Phi_J| = %.2e  (scale %.2e)'%(w,np.abs(Phi-S).max(),np.abs(S).max()))

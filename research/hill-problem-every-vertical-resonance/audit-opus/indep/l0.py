from near import find_e,rot
from hk import *
def cubicmap(e,xi):
    s=L(10)**-4;f=lambda t:(half(e,t*xi,2)-half(e,-t*xi,2))/2
    A=np.array([[L(j)**p for p in (1,3,5,7)] for j in (1,2,3,4)],dtype=L)
    return solve(A,np.array([f(j*s) for j in (1,2,3,4)]))[1]/s**3
def val(e):
    M=FM(e)[1];d=L(10)**-6;Mp=(8*(FM(e+d)[1]-FM(e-d)[1])-(FM(e+2*d)[1]-FM(e-2*d)[1]))/(12*d)
    md=modes(e,M);v,x,y,b,c,k=md[0];th=np.arccos(v)
    P=x/x[0];Q=y/x[0]      # R_j=P cos+Q sin
    A=ABC(e,M,md)[0];D=weights(e,md)[0];al=4*A/D/x[0]**2
    n=8;ts=[2*pi*j/n for j in range(n)]
    G=[al*(Mp@(P*np.cos(t)+Q*np.sin(t)))+cubicmap(e,P*np.cos(t)+Q*np.sin(t)) for t in ts]
    Z0=0
    Mf=M.astype(float)
    tot=0
    for j in (1,3):
        co=sum(g*np.cos(j*t) for g,t in zip(G,ts))/n;si=sum(g*np.sin(j*t) for g,t in zip(G,ts))/n
        Gj=(co.astype(float)-1j*si.astype(float))
        Z,res,rk,sv=np.linalg.lstsq(np.exp(1j*j*float(th))*np.eye(4)-Mf,Gj,rcond=1e-9)
        tot+=2*Z.real
        print('  freq',j,'residual',np.linalg.norm((np.exp(1j*j*float(th))*np.eye(4)-Mf)@Z-Gj),'sv',sv)
    L0=tot[3]-float(k)*tot[0]
    dP=-(k*k+1+2*e*e-12*e*e-4*e*k)/(1+2*e*e)
    return float(al),L0,L0+float(k-2*e*(1+dP)-2*al)
if __name__=='__main__':
    print('event2',val(e_of_h(L('0.660449385'))))
    print('17/57',val(find_e(0,L(17)/57,.375,.385)))

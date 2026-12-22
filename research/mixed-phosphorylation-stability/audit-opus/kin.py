"""Numerical helpers (floating point). Nothing here is a proof."""
import numpy as np
keep=[0,2,3,4,6,8]
IN=[(0,1),(2,),(2,),(3,),(4,5),(6,),(6,),(7,5),(8,),(8,)]
OUT=[(2,),(0,1),(3,),(4,1),(6,),(4,5),(7,5),(8,),(7,5),(0,5)]
G=np.zeros((9,10))
for j in range(10):
    for i in IN[j]: G[i,j]-=1
    for i in OUT[j]: G[i,j]+=1
L=np.zeros((9,6))
for j,i in enumerate(keep): L[i,j]=1
L[1,[1,2]]=-1; L[5,[4,5]]=-1; L[7,:]=-1
def steady(kr,q,k,f):
    k1,k2,k3,k4,k5,k6,k7,k8,k9,k10=kr
    x3=q/k3;x4=q/k4;x7=q/k7;x9=q/k10
    return np.array([(k2+k3)*x3/(k1*k),k,x3,x4,(k6+k7)*x7/(k5*f),f,x7,(k9+k10)*x9/(k8*f),x9])
def totals(x): return np.array([x[1]+x[2]+x[3],x[5]+x[6]+x[8],x[0]+x[2]+x[3]+x[4]+x[6]+x[7]+x[8]])
def rhs(kr,x):
    r=np.array([kr[j]*np.prod([x[i] for i in IN[j]]) for j in range(10)]); return G@r
def jac9(kr,x):
    D=np.zeros((10,9))
    for j in range(10):
        if len(IN[j])==1: D[j,IN[j][0]]=kr[j]
        else:
            a,b=IN[j]; D[j,a]=kr[j]*x[b]; D[j,b]=kr[j]*x[a]
    return G@D
def jac(kr,x): return (jac9(kr,x)@L)[keep]
def Bil(kr,v,w):
    V=L@v;W=L@w; r=np.zeros(10,complex)
    for j in (0,4,7):
        a,b=IN[j]; r[j]=kr[j]*(V[a]*W[b]+V[b]*W[a])
    return (G@r)[keep]
def crit(kr,x):
    """max real part of the complex pair closest to the imaginary axis"""
    e=np.linalg.eigvals(jac(kr,x)); return e.real.max()
def l1(kr,x):
    A=jac(kr,x); w,V=np.linalg.eig(A); i=np.argmin(abs(w.real)+1e9*(w.imag<=0)); om=w[i].imag; v=V[:,i]
    wl,U=np.linalg.eig(A.T); j=np.argmin(abs(wl-w[i])); p=U[:,j]; p=p/(p@v)
    I=np.eye(6); h11=np.linalg.solve(-A,Bil(kr,v,v.conj())); h20=np.linalg.solve(2j*om*I-A,Bil(kr,v,v))
    g=p@(2*Bil(kr,v,h11)+Bil(kr,v.conj(),h20)); return g.real/(2*om),om,w[i]

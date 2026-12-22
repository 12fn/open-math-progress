"""Numerical periodic orbits by Fourier collocation + pseudo-arclength continuation. Floating point only."""
import numpy as np, warnings; warnings.filterwarnings('ignore')
from kin import *
from scipy.linalg import expm
def Dmat(M):  # odd M, period 2pi
    j=np.arange(M); d=j[:,None]-j[None,:]; h=2*np.pi/M
    with np.errstate(all='ignore'): D=.5*(-1.0)**d/np.sin(d*h/2)
    D[np.arange(M),np.arange(M)]=0; return D
def field6(kr,tot,Y):   # Y (M,6)
    K,P,S=tot; x=np.zeros((len(Y),9)); x[:,keep]=Y
    x[:,1]=K-Y[:,1]-Y[:,2]; x[:,5]=P-Y[:,4]-Y[:,5]; x[:,7]=S-Y.sum(1); return x
def F6(kr,x):
    r=np.empty((len(x),10))
    for j in range(10): r[:,j]=kr[j]*np.prod(x[:,IN[j]],axis=1)
    return (r@G.T)[:,keep]
def J6(kr,x): return np.array([jac(kr,xx) for xx in x])
class Fam:
    """par -> (kr, x*)"""
    def __init__(s,f): s.f=f
    def tot(s,p): return totals(s.f(p)[1])
def resid(fam,U,M,ref):
    Y=U[:6*M].reshape(M,6); om,p=U[6*M],U[6*M+1]; kr,xs=fam.f(p); x=field6(kr,totals(xs),Y)
    D=Dmat(M); return np.r_[(om*(D@Y)-F6(kr,x)).ravel(),np.sum((Y)*(D@ref))]
def Jres(fam,U,M,ref):
    Y=U[:6*M].reshape(M,6); om,p=U[6*M],U[6*M+1]; kr,xs=fam.f(p); x=field6(kr,totals(xs),Y); D=Dmat(M)
    A=np.zeros((6*M+1,6*M+2)); A[:6*M,:6*M]=om*np.kron(D,np.eye(6)); Js=J6(kr,x)
    for m in range(M): A[6*m:6*m+6,6*m:6*m+6]-=Js[m]
    A[:6*M,6*M]=(D@Y).ravel(); h=1e-6*abs(p)
    k2,x2=fam.f(p+h);k3,x3=fam.f(p-h)
    A[:6*M,6*M+1]=-((F6(k2,field6(k2,totals(x2),Y))-F6(k3,field6(k3,totals(x3),Y)))/(2*h)).ravel()
    A[6*M,:6*M]=(D@ref).ravel(); return A
def floquet(fam,U,M,sub=4):
    """multipliers by integrating the variational equation with 2-stage Gauss-type exponential steps on interpolated orbit"""
    Y=U[:6*M].reshape(M,6); om,p=U[6*M],U[6*M+1]; kr,xs=fam.f(p); tot=totals(xs)
    n=max(sub*M,2000); th=(np.arange(n)[:,None]+np.array([.5-3**.5/6,.5+3**.5/6]))*2*np.pi/n
    c=np.fft.fft(Y,axis=0)/M; fr=np.fft.fftfreq(M,1/M)
    def at(t): return np.real(np.exp(1j*np.outer(t,fr))@c)
    h=2*np.pi/om/n; a=field6(kr,tot,at(th[:,0])); b=field6(kr,tot,at(th[:,1])); Q=np.eye(6)
    for i in range(n):
        A1=jac(kr,a[i]);A2=jac(kr,b[i]); Q=expm(h/2*(A1+A2)+3**.5/12*h*h*(A2@A1-A1@A2))@Q
    e=np.linalg.eigvals(Q); return e[np.argsort(-abs(e))]
def scale(U,M):
    Y=U[:6*M].reshape(M,6); s=np.tile(np.abs(Y).mean(0),M)*np.sqrt(M*6); return np.r_[s,abs(U[6*M]),abs(U[6*M+1])]
def newton(fam,U,M,tan,ds,Uo,sc,it=12):
    ref=Uo[:6*M].reshape(M,6)
    for _ in range(it):
        r=np.r_[resid(fam,U,M,ref),tan@((U-Uo)/sc)-ds]; A=np.vstack([Jres(fam,U,M,ref)*sc,tan]); d=np.linalg.solve(A,-r)*sc
        U=U+d
        if np.max(abs(d/sc))<1e-9: return U
    return None
def start(fam,p0,amp,M):
    kr,xs=fam.f(p0); A=jac(kr,xs); w,V=np.linalg.eig(A); i=np.argmin(abs(w.real)+1e9*(w.imag<=0)); v=V[:,i]; v=v/max(abs(v)/xs[keep])
    th=2*np.pi*np.arange(M)/M; Y=xs[keep]+amp*np.real(np.exp(1j*th)[:,None]*v[None,:]); T=np.real(np.exp(1j*th)[:,None]*v[None,:])
    return np.r_[Y.ravel(),w[i].imag,p0],np.r_[T.ravel(),0,0]
def refine(U,M,M2):
    Y=U[:6*M].reshape(M,6); c=np.fft.fft(Y,axis=0)/M; fr=np.fft.fftfreq(M,1/M); th=2*np.pi*np.arange(M2)/M2
    return np.r_[np.real(np.exp(1j*np.outer(th,fr))@c).ravel(),U[6*M:]]
def tail(U,M):
    Y=U[:6*M].reshape(M,6); c=abs(np.fft.fft(Y/np.abs(Y).max(0),axis=0))/M; return c[M//2-1:M//2+2].max()
def continuation(fam,p0,M=21,amp=.02,steps=60,ds=.02,dsmax=.2,cb=None,Mmax=161):
    Uo,T=start(fam,p0,1e-9,M); sc=scale(Uo,M); tan=T/sc; tan/=np.linalg.norm(tan); out=[]
    for s in range(steps):
        U=newton(fam,Uo+ds*tan*sc,M,tan,ds,Uo,sc)
        if U is None:
            ds/=2
            if ds<1e-6: print('stuck'); break
            continue
        if tail(U,M)>1e-7 and M<Mmax:
            M2=min(int(M*1.4)//2*2+1,Mmax); Uo=refine(Uo,M,M2); U=refine(U,M,M2); M=M2
            U0=U.copy(); sc=scale(U,M); t=(U-Uo)/sc; t/=np.linalg.norm(t); U=newton(fam,U,M,t,0,U0,sc) 
            if U is None: print('refine fail'); break
        t=(U-Uo)/scale(U,M); tan=t/np.linalg.norm(t); Uo=U; sc=scale(U,M); out.append((U,M)); ds=min(ds*1.3,dsmax)
        if cb and cb(U,M): break
    return out

"""Numerical: attracting cycle at Table 1 rates, P=2063/450,S=6029/225, as K grows; test of Conj 6.2(2) waveform clause."""
from cyc import *; from scipy.optimize import brentq
T1=np.array([1,1,1,1,100,1,.9,3,1,100.]); P,S=2063/450,6029/225
def xK(K):
    A=lambda q:2809*q/900+322*q/(900*(P-1009*q/900))
    # solve in e=4-q for accuracy
    g=lambda le:(lambda q:2*q+2*q/(S-A(q))-K)(4-np.exp(le))
    q=4-np.exp(brentq(g,np.log(1e-13),np.log(3.9),xtol=1e-15)); f=P-1009*q/900; k=K-2*q
    return steady(T1,q,k,f)
fam=Fam(lambda K:(T1,xK(K)))
def driven_mult(U,M,K):
    """multipliers of the 3-dim system for (x7,x9,x8+x9) driven by x5(t)"""
    Y=U[:6*M].reshape(M,6); om=U[6*M]; c=np.fft.fft(Y,axis=0)/M; fr=np.fft.fftfreq(M,1/M); n=4000; h=2*np.pi/om/n
    X=np.eye(3); th=(np.arange(n)+.5)*2*np.pi/n; Z=np.real(np.exp(1j*np.outer(th,fr))@c); x=field6(T1,fam.tot(K),Z)
    for i in range(n):
        d,f,g=x[i,4],x[i,5],x[i,7]; X=expm(h*np.array([[-100*d-1.9,-100*d,0],[-3*g,-3*f-3*g-101,3*f],[.9,-100,0]]))@X
    return np.linalg.eigvals(X)
if __name__=='__main__':
    p0=brentq(lambda K:crit(T1,xK(K)),11,12.5,xtol=1e-12); print('Hopf K',p0,'l1',l1(T1,xK(p0))[0])
    targets=[12,13,15,20,50,100,300,1000,3000,1e4,1e5,1e6]; res={}
    class S_: prev=None
    famL=Fam(lambda s:fam.f(np.exp(s)))
    def cb(U,M):
        L=U[-1]
        if S_.prev is not None:
            for K in targets:
                if (S_.prev[0][-1]-np.log(K))*(L-np.log(K))<=0 and K not in res:
                    V=refine(U,M,max(M,101)); m=max(M,101); V[-1]=np.log(K); ref=V[:6*m].reshape(m,6).copy()
                    for _ in range(12):
                        r=resid(famL,V,m,ref); A=Jres(famL,V,m,ref)[:,:-1]; s=scale(V,m)[:-1]; V[:-1]-=np.linalg.solve(A*s,r)*s
                    Y=V[:6*m].reshape(m,6); c=np.fft.fft(Y[:,3])/m; fr=np.fft.fftfreq(m,1/m); w=np.real(np.exp(1j*np.outer(np.linspace(0,2*np.pi,20001),fr))@c)
                    W=V.copy(); W[-1]=K; x=field6(None,fam.tot(K),Y)
                    print('K=%g period %.9f x5 min %.9f max %.9f (x5*=%.6f) minx %.3g floquet %s driven %s resid %.1e tail %.1e'%(K,2*np.pi/V[-2],w.min(),w.max(),xK(K)[4],x.min(),np.round(floquet(fam,W,m,sub=20)[:3],5),np.round(abs(driven_mult(V,m,K)),5),abs(resid(famL,V,m,ref)).max(),tail(V,m)),flush=True)
                    res[K]=(2*np.pi/V[-2],w.min(),w.max())
        S_.prev=(U.copy(),M); return L>np.log(1.2e6)
    continuation(famL,np.log(p0),steps=200,cb=cb,ds=.02,dsmax=.3)
    r=res; print('K*(T_K-T_1e6), K*(max_K-max_1e6):',[(K,K*(r[K][0]-r[1e6][0]),K*(r[K][2]-r[1e6][2])) for K in (300,1000,3000,1e4,1e5) if K in r and 1e6 in r])

from cyc import *; import sys
def fA(u): return np.array([300/u,1,.5,.1,7500,1,.5,101/6,1,100.]),np.array([u,.01,2,10,.4,.001,2,60,.01])
famA=Fam(fA); u0=0.0727357077229511
T1=np.array([1,1,1,1,100,1,.9,3,1,100.])
def fT(q,k): return Fam(lambda f:(T1,steady(T1,q,k,f)))
if __name__=='__main__':
    which=sys.argv[1]
    if which=='A': fam,p0=famA,u0
    else:
        q,k=float(sys.argv[2]),float(sys.argv[3]); fam=fT(q,k); from scipy.optimize import brentq
        p0=brentq(lambda f:crit(T1,steady(T1,q,k,f)),.05,.0625,xtol=1e-15) if len(sys.argv)<5 else float(sys.argv[4])
    print('hopf',p0,fam.tot(p0)); n=[0]
    def cb(U,M):
        n[0]+=1; Y=U[:6*M].reshape(M,6); p=U[-1]; 
        if n[0]%2: return False
        m=floquet(fam,U,M); x=field6(None,fam.tot(p),Y); print('p/p0-1=%+.6e T=%.5f M=%d x5=[%.5g,%.5g] (x*=%.5g) minx=%.2g mult %s'%(p/p0-1,2*np.pi/U[-2],M,Y[:,3].min(),Y[:,3].max(),fam.f(p)[1][4],x.min(),np.round(m[:3],5)),flush=True)
        return x.min()<0
    out=continuation(fam,p0,steps=int(sys.argv[-1]) if which=='A' and len(sys.argv)>2 else 70,cb=cb)

"""Round rate constants, each within a factor 2 of Table 1, with a WIDE bistable window. Family: flux q, k=x2 fixed, f=x6 varies.
Proves: steady state exponentially stable (exact Hurwitz), and both periodic orbits (via p1_orbit_proof.prove)."""
import sys,sympy as sp
from p1_orbit_proof import *; from cyc import *
KR=[Q(a) for a in ('1','1','9/10','3/5','180','3/5','3/2','2','3/5','180')]; q,k=Q(12,5),Q(7,5)
def exact(f):
    a=KR; x7=q/a[6];x9=q/a[9]; return [(a[1]+a[2])*q/(a[2]*a[0]*k),k,q/a[2],q/a[3],(a[5]+a[6])*x7/(a[4]*f),f,x7,(a[8]+a[9])*x9/(a[7]*f),x9]
krf=np.array([float(a) for a in KR]); fam=Fam(lambda f:(krf,steady(krf,float(q),float(k),f)))
def hurwitz(xs):
    J=sp.Matrix([[sp.Rational(v.numerator,v.denominator) for v in linQ(KR,xs,[Q(int(i==j)) for i in range(6)])] for j in range(6)]).T
    c=J.charpoly().all_coeffs(); H=sp.Matrix(6,6,lambda i,j:c[2*j-i+1] if 0<=2*j-i+1<=6 else 0); return [H[:m,:m].det() for m in range(1,7)]
if __name__=='__main__':
    fs=np.logspace(-3,0,4000); c=np.array([crit(krf,steady(krf,float(q),float(k),f)) for f in fs]); r=[brentq(lambda f:crit(krf,steady(krf,float(q),float(k),f)),fs[i],fs[i+1],xtol=1e-15) for i in range(len(fs)-1) if c[i]*c[i+1]<0]
    for f0 in r: print('Hopf f=%.10f'%f0,'l1',l1(krf,steady(krf,float(q),float(k),f0))[:2],'totals',totals(steady(krf,float(q),float(k),f0)))
    f0=r[0]; br=continuation(fam,f0,steps=90,ds=.01,dsmax=.1); ps=np.array([b[0][-1] for b in br]); print('min f/f0-1',ps.min()/f0-1,'max',ps.max()/f0-1)
    if len(sys.argv)>1:
        f=Q(sys.argv[1]); xs=exact(f); assert steadyQ(KR,xs); print('f',f,'x*',[str(v) for v in xs]); print('totals K,P,S',xs[1]+xs[2]+xs[3],xs[5]+xs[6]+xs[8],xs[0]+xs[2]+xs[3]+xs[4]+xs[6]+xs[7]+xs[8])
        H=hurwitz(xs); print('steady state exponentially stable (exact Hurwitz determinants all positive):',all(h>0 for h in H)); print('eigs',np.linalg.eigvals(jac(krf,fam.f(float(f))[1])))
        p1=float(f); done=0
        for a,b in zip(br,br[1:]):
            if (a[0][-1]-p1)*(b[0][-1]-p1)<=0 and done<2:
                done+=1; U,M=a if abs(a[0][-1]-p1)<abs(b[0][-1]-p1) else b; m=max(81,M); U=refine(U,M,m);M=m; U[-1]=p1; ref=U[:6*M].reshape(M,6).copy()
                for _ in range(15):
                    rr=resid(fam,U,M,ref); AA=Jres(fam,U,M,ref)[:,:-1]; s=scale(U,M)[:-1]; U[:-1]-=np.linalg.solve(AA*s,rr)*s
                Y=U[:6*M].reshape(M,6); print('--- cycle: period',2*np.pi/U[-2],'x5',Y[:,3].min(),Y[:,3].max(),'multipliers',np.round(floquet(fam,U,M)[:3],6),'tail',tail(U,M),flush=True)
                for N,Na in ((24,16),(40,20),(60,30),(100,50)):
                    if prove(KR,xs,Y,U[-2],N,Na,verbose=False): break

"""Second stability method: finite volumes on the full sphere in x=cos(theta), tanh albedo with steepness sm per degC,
Newton from the deposited/polished step solution, then count positive eigenvalues of the Jacobian."""
import numpy as np, sys
from scipy.linalg import solve_banded,eigvalsh_tridiagonal
from hp import match,ev,mpf
A,B,D=203.,2.09,.208*2.09; n=6000; h=2/n; xf=np.linspace(-1,1,n+1); x=(xf[1:]+xf[:-1])/2; c=np.sin(np.pi/8)
land=abs(x)<c; k=D*(1-xf**2)/h**2; k[0]=k[-1]=0
thr=np.where(land,-1.,-10.); aw=np.where(land,.7,.94)
def run(name,Q,te,tp,sm):
    r=match(te,tp,mpf(repr(Q))); assert r[4]<1e-20
    P=[(float(min(t,t+H)),float(max(t,t+H)),float(t),[float(q) for q in a]) for t,H,a,_ in r[2][3]+r[3][3]]
    th=np.arccos(abs(x)); T=np.zeros(n)
    for lo,hi,t,a in P:
        m=(th>=lo-1e-12)&(th<=hi+1e-12); T[m]=np.polyval(a[::-1],th[m]-t)
    T0=T.copy(); s=Q*(1.239-.716*x*x)
    for it in range(60):
        u=np.tanh((T-thr)*sm); f=.4+(aw-.4)*(1+u)/2; df=(aw-.4)/2*sm*(1-u*u)
        F=np.zeros(n); fl=k[1:-1]*(T[1:]-T[:-1]); F[:-1]+=fl; F[1:]-=fl; F+=s*f-A-B*T
        d=-(k[1:]+k[:-1])-B+s*df; e=k[1:-1]
        if abs(F).max()<1e-6: break
        ab=np.zeros((3,n)); ab[0,1:]=e; ab[1]=d; ab[2,:-1]=e; dT=solve_banded((1,1),ab,-F); T+=dT*min(1,.5/abs(dT).max())
    w=eigvalsh_tridiagonal(d,e,select='v',select_range=(0,1e9))
    print(f'{name:22s} Q {Q} sm {sm}: residual {abs(F).max():.1e}, max change from step solution {abs(T-T0).max():.3f}, area mean {T.mean():.3f}, positive eigenvalues {len(w)}',flush=True)
for a in (('no-ice-cont B1',271.3,13.24193,-21.36077),('no-ice-cont B2',271.3,11.87407,-27.87123),('no-ice-cont B3',275.5,5.96305,-40.54551),('no-ice-cont B3',277.0,5.4,-41.2) ,
  ('claim row 3',297.,-7.84133,-24.87038),('claim row 4',297.,-1.735794,-39.892768),('claim row 5',297.,-1.297613,-38.334187),('claim row 47',297.,4.090806,-41.993903)):
    for sm in (20,100):
        try: run(*a,sm)
        except Exception as ex: print(a[0],a[1],sm,'failed',type(ex).__name__)

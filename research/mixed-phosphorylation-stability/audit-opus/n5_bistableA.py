"""Numerical bistability picture at u=37/500 in the Theorem A family (class K=1201/100,P=2011/1000,S=u+7441/100)."""
from n4_branchA import *; from scipy.integrate import solve_ivp
U0=37/500
res=[]
prev=[None]
branch=continuation(famA,u0,steps=34)
ps=np.array([b[0][-1] for b in branch]); amp=[np.ptp(b[0][:-2].reshape(-1,6)[:,3]) for b in branch]
i=ps.argmax(); print('fold: u/u*-1 = %.5f, u=%.6f, amp x5 %.4g'%(ps[i]/u0-1,ps[i],amp[i]))
cyc=[]
for a,b in zip(branch,branch[1:]):
    if (a[0][-1]-U0)*(b[0][-1]-U0)<0:
        U,M=(a if abs(a[0][-1]-U0)<abs(b[0][-1]-U0) else b); U=U.copy(); U=refine(U,M,81); M=81; U[-1]=U0; ref=U[:6*M].reshape(M,6).copy()
        for _ in range(15):
            r=resid(famA,U,M,ref); A=Jres(famA,U,M,ref)[:,:-1]; s=scale(U,M)[:-1]; U[:-1]-=np.linalg.solve(A*s,r)*s
        Y=U[:6*M].reshape(M,6); m=floquet(famA,U,M); x=field6(None,famA.tot(U0),Y)
        print('cycle at u=0.074: period %.6f'%(2*np.pi/U[-2]),'multipliers',np.round(m[:4],6),'resid',abs(resid(famA,U,M,ref)).max(),'tail',tail(U,M))
        for n in range(9): print('   x%d in [%.6g, %.6g], steady %.6g'%(n+1,x[:,n].min(),x[:,n].max(),fA(U0)[1][n]))
        cyc.append((U,M))
kr,xs=fA(U0); tot=totals(xs)
def run(y0,T):
    f=lambda t,y:F6(kr,field6(kr,tot,y[None]))[0]; j=lambda t,y:jac(kr,field6(kr,tot,y[None])[0])
    return solve_ivp(f,(0,T),y0,method='LSODA',jac=j,rtol=1e-10,atol=1e-13,dense_output=True)
def late(d,T=6000):
    """disturb: move d of S0 into x1 from x8"""
    y=xs[keep].copy(); y[0]+=d; s=run(y,T); t=np.linspace(T-100,T,2000); return np.ptp(s.sol(t)[3]),s
for d in (.05,.1,.2,.3,.5,1,2,5): print('x1 += %g (x8 -= same): late peak-to-peak x5 = %.5g'%(d,late(d)[0]))
lo,hi=0,None
for d in (.05,.1,.2,.3,.5,1,2,5):
    if late(d)[0]>.005: hi=d;break
    lo=d
if hi:
    for _ in range(14):
        m=(lo+hi)/2
        if late(m,9000)[0]>.004: hi=m
        else: lo=m
    print('threshold on this ray d in',lo,hi)

"""The expansion (16.1) in the proof of Theorem Q (b) (proof.md, section 16) in 50-digit arithmetic: servers (1,2,2,3) and two more, workloads c_i(1+a_i/N^2).
N^3 times the differences of 1-TH between the allocations is compared with the limits of the text for N = 50 to 400: the errors have to fall like 1/N.
A test, not part of the proof. Needs the Python package mpmath."""
import sys
if not __debug__: sys.exit("do not run with -O")
if len(sys.argv)>1: sys.exit("unknown argument: this program takes none")
from mpmath import mp, mpf
mp.dps=50
def Lc(c,y):
    B=mpf(1)
    for k in range(1,c+1): B=y*B/(k+y*B)
    return y+(c*B/(c-y*(1-B)))*y/(c-y)
fac=lambda n: 1 if n<2 else n*fac(n-1)
E=lambda c,y: sum((c-k)*mpf(y)**k/fac(k) for k in range(c)); dE=lambda c,y: sum((c-k)*mpf(y)**(k-1)/fac(k-1) for k in range(1,c))
low={c:c*dE(c,c)/E(c,c) for c in (1,2,3)}; up={c:Lc(c+1,mpf(c)) for c in (1,2,3)}; dl={c:up[c]-low[c] for c in (1,2,3)}
print("delta",[mp.nstr(dl[c],8) for c in (1,2,3)])
cs=(1,2,2,3); D=[dl[c]-dl[2] for c in cs]; K=up[1]+up[3]+2*low[2]
def TH(r,c,N):
    g=[mpf(1)]+[mpf(0)]*N
    for x,k in zip(r,c):
        a=[mpf(1)]
        for n in range(1,N+1): a.append(a[-1]*x/min(n,k))
        g=[mp.fdot(g[:n+1],a[n::-1]) for n in range(N+1)]
    return g[N-1]/g[N]
eta=mpf(1)/2; lim=(-eta,4*D[0]*D[3]/3+eta,mpf(0)); err={}
for N in (50,100,200,400):
    r=[]
    for i,c in enumerate(cs):
        a=2*D[i]; y=-eta if c==2 else 0; lam=y-(a*a/3-a/2+a*(1-K)); r.append(c*(1+(a+2*lam/N)/N**2))
    t={u:TH(r,[c+k for c,k in zip(cs,u)],N) for u in ((1,0,0,1),(0,1,1,0),(1,1,0,0),(0,1,0,1))}; m=t[(1,1,0,0)]
    d=[(m-t[u])*N**3 for u in ((1,0,0,1),(0,1,1,0),(0,1,0,1))]; assert all(mp.isfinite(x) for x in d); err[N]=[x-l for x,l in zip(d,lim)]
    print(N,"cost minus cost of {p,m up}, times N^3: pq up %.4f, mm up %.4f, qm up %.4f"%tuple(map(float,d)),flush=True)
print("limits of the text: pq up %.4f, mm up %.4f, qm up %.4f"%tuple(map(float,lim)))
for N in (50,100,200):
    q=[err[2*N][i]/err[N][i] for i in range(3)]; print("error at",2*N,"over error at",N,":",*("%.3f"%float(x) for x in q)); assert all(abs(x-mpf(1)/2)<(0.06 if N==50 else 0.03) for x in q),"the errors fall like 1/N"
ext=[2*err[400][i]-err[200][i] for i in range(3)]; print("distance to the limits after one extrapolation step:",*("%.4f"%float(x) for x in ext)); assert all(abs(x)<0.05 for x in ext),ext
print("CHECK PASSED")

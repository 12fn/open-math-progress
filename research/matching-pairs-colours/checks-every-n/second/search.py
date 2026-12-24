# Looks for counterexamples to Theorem 1 from the definition. Floating point: evidence only.
# (a) free maximisation of D(p) over the simplex, 3..6 colours, many starts; (b) two or three large colours of any weights and n equal small ones, exact lumped chain.
import sys,itertools,numpy as np
if not __debug__: sys.exit("Run this without -O: the checks are assert statements.")
from scipy.optimize import minimize,minimize_scalar
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7)
def law(P,mult):
    """law of the colour type of the first match. types with mult 1: seen by nobody/left/right. The last type may have mult n: (i,j) colours seen left/right."""
    s=len(P)-1; a=np.array(P[:-1],float); n=mult; u=P[-1]
    st=[(t,i,j) for t in itertools.product((0,1,2),repeat=s) for i in range(n+1) for j in range(n+1-i)]
    st.sort(key=lambda z:-(sum(x>0 for x in z[0])+z[1]+z[2])); V={}
    for z in st:
        t,i,j=z; r=np.zeros((2,s+1)); stay=[0.,0.]
        for side in(0,1):
            for c in range(s):
                if a[c]==0: continue
                if t[c]==0: tt=t[:c]+(1+side,)+t[c+1:]; r[side]+=a[c]*V[(tt,i,j)][1-side]
                elif t[c]==1+side: stay[side]+=a[c]
                else: r[side][c]+=a[c]
            own,oth=(i,j) if side==0 else (j,i); stay[side]+=own*u; r[side][s]+=oth*u; f=n-i-j
            if f and u>0: r[side]+=f*u*V[(t,i+(side==0),j+(side==1))][1-side]
        d=1-stay[0]*stay[1]; v0=(r[0]+stay[0]*r[1])/d if d>1e-14 else r[0]; V[z]=(v0,r[1]+stay[1]*v0)
    return V[((0,)*s,0,0)][0]
def D(P,mult):
    Y=law(P,mult); w=np.array(P,float)**2; w[-1]*=mult; X=w/w.sum(); return np.maximum(X-Y,0).sum()
def best_family(n):
    f=lambda x:-D([x,(1-x)/n],n); g=max(np.linspace(.02,.95,60),key=lambda x:-f(x)); r=minimize_scalar(f,bounds=(max(g-.03,1e-3),min(g+.03,.999)),method='bounded',options=dict(xatol=1e-10)); return -r.fun,r.x
sm=lambda z:np.exp(z-z.max())/np.exp(z-z.max()).sum(); worst=-9
for N,starts in((3,60),(4,40),(5,16),(6,5)):
    m,x=best_family(N-1); top=0; pb=None
    for _ in range(starts):
        z=rng.normal(size=N)*rng.choice([.3,1,2]); f=lambda z:-D(np.append(sm(z)[:-1],sm(z)[-1]),1); r=minimize(f,z,method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-12,maxiter=250*N,maxfev=250*N))
        if -r.fun>top: top=-r.fun; pb=np.sort(sm(r.x))[::-1]
    worst=max(worst,top-m); print(f"free search {N} colours, {starts} starts: best {top:.9f}  family {m:.9f} at x={x:.6f}  difference {top-m:.2e}  p={np.round(pb,5)}",flush=True)
for s,ns in((2,(2,3,5,8,12,20,30)),(3,(2,4,7,12))):
    for n in ns:
        m,x=best_family(n+s-1); top=0; pb=None; cap=0 if s*n>40 else 0
        for tr in range(14 if n<=12 else 5):
            z0=np.append(rng.normal(size=s)*1.0+rng.normal(),0); z0[:s]+=-.5*np.log(n)*rng.random()+.5*np.log(n)*0
            def f(z):
                e=np.exp(z-z.max()); tot=e[:-1].sum()+n**.5*e[-1]*1.0; P=e/tot; P[-1]=P[-1]*n**.5/n; return -D(P,n)
            r=minimize(f,z0,method='Nelder-Mead',options=dict(xatol=1e-6,fatol=1e-11,maxfev=130*s))
            if -r.fun>top: top=-r.fun; e=np.exp(r.x-r.x.max()); tot=e[:-1].sum()+n**.5*e[-1]; pb=e/tot; pb[-1]/=n**.5
        worst=max(worst,top-m); print(f"{s} free colours + {n} equal: best {top:.9f}  family on {n+s} colours {m:.9f}  difference {top-m:.2e}  free weights {np.round(np.sort(pb[:-1])[::-1],5)} equal weight {pb[-1]:.5f}",flush=True)
print("largest (found - family):",f"{worst:.2e}")
assert worst<1e-9

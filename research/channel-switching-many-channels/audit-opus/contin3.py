"""Referee's own continuous-time evaluator for n=3 (cyclic order, leave only bad).
Ages in units of a. A policy is a function m(y): minimum stay when the next channel has age y at entry;
afterwards leave as soon as bad. Policy evaluation by collocation, no simulation, no grid in time."""
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
from numpy.polynomial import chebyshev as Ch
from scipy.optimize import minimize_scalar
from math import exp,log
import warnings; warnings.filterwarnings('ignore')
class Ev:
    def __init__(s,a,c,kinks,deg=10,extra=(.15,.35,.6,.9,1.3,1.8,2.5,3.5,5.,7.5)):
        s.a,s.b,s.c=a,1-a,c
        pts=sorted(set([0.]+[a*(1-exp(-k)) for k in list(kinks)+list(extra)]+[a]))
        q=[pts[0]]
        for x in pts[1:]:
            if x-q[-1]>1e-9*a:q.append(x)
        q[-1]=a; s.br=np.array(q); s.d=deg
        t=np.cos(np.pi*(np.arange(deg)+.5)/deg)            # Chebyshev nodes
        s.t=t; s.inv=np.linalg.inv(Ch.chebvander(t,deg-1))
        s.nodes=np.concatenate([(l+h)/2+(h-l)/2*t for l,h in zip(s.br[:-1],s.br[1:])])
        s.M=len(s.nodes); s.gx,s.gw=leggauss(14)
    def row(s,p):
        p=np.atleast_1d(p); R=np.zeros((len(p),s.M))
        i=np.clip(np.searchsorted(s.br,p,side='right')-1,0,len(s.br)-2)
        l,h=s.br[i],s.br[i+1]; z=np.clip((2*p-l-h)/(h-l),-1,1)
        B=Ch.chebvander(z,s.d-1)@s.inv
        for k in range(len(p)): R[k,i[k]*s.d:(i[k]+1)*s.d]=B[k]
        return R
    def S(s,pu,pv):                                      # linear in (F0,F1,g), returns coeffs and const
        R=s.row(pv); pu=np.atleast_1d(pu)[:,None]
        return np.hstack([(1-pu)*R,pu*R,np.zeros((len(R),1))]),-s.c*np.ones(len(R))
    def V1(s,u,v):
        a,b=s.a,s.b; q0=a*(1-exp(-v)); qs=[q0]+[x for x in s.br if x>q0+1e-13]
        om=[((a-q)/(a-q0))**b if q0<a else 0 for q in qs]; om[-1]=0.
        X=[];Wt=[]
        for h,l in zip(om[:-1],om[1:]):
            # extra split near omega=0 for accuracy
            X.append((h+l)/2+(h-l)/2*s.gx); Wt.append((h-l)/2*s.gw)
        om=np.concatenate(X);wt=np.concatenate(Wt); w=om**(1/b)
        A,k=s.S(a-a*exp(-u)*w,a-a*exp(-v)*w)
        co=wt@A; co[-1]-=a/b; return co,wt@k+a/b
    def rhs(s,y,m):
        a,b=s.a,s.b; u,v=y+m,m; e=exp(-m)
        A,k=s.S(a*(1-exp(-u)),a*(1-exp(-v))); B,j=s.V1(u,v); out=[]
        for x in (0,1):
            P=a*(1-e)+x*e; rew=a*(a*m+(x-a)*(1-e))
            co=(1-P)*A[0]+P*B; co[-1]-=a*m; out.append((co,rew+(1-P)*k[0]+P*j))
        return out
    def solve(s,mf):
        n=2*s.M+1; Q=np.zeros((n,n));r=np.zeros(n)
        for k,p in enumerate(s.nodes):
            y=-np.log1p(-p/s.a)
            for x,(co,cst) in enumerate(s.rhs(y,mf(y))):
                i=k+x*s.M; Q[i]=-co; Q[i,i]+=1; r[i]=cst
        Q[-1]=np.hstack([np.zeros(s.M),s.row(s.a)[0],[0]])
        s.z=np.linalg.solve(Q,r); return s.z[-1]
    def val(s,y,m): co,cst=s.rhs(y,m)[0]; return co@s.z+cst
def timer(a,c,s,kind):
    E=Ev(a,c,[s,2*s] if kind=='gap' else [s,s/2]); return E.solve((lambda y:s) if kind=='gap' else (lambda y:max(s-y,0.)))
def best(a,c,kind):
    ss=np.exp(np.linspace(log(.004),log(9),34)); v=[timer(a,c,x,kind) for x in ss]; i=int(np.argmax(v))
    r=minimize_scalar(lambda x:-timer(a,c,exp(x),kind),bounds=(log(ss[max(i-1,0)]),log(ss[min(i+1,33)])),method='bounded',options=dict(xatol=1e-7))
    return exp(r.x),-r.fun
def optimal(a,c,s0,iters=9):
    mf=lambda y:max(s0-y,0.); y0=s0; hist=[]
    for it in range(iters):
        E=Ev(a,c,[y0]); g=E.solve(mf); hist.append(g)
        # greedy improvement: best wait m for a bad entry, on Chebyshev nodes of [0,y*]
        def bm(y):
            # stationarity via golden search on a bracket around the previous wait
            f=lambda m:-E.val(y,m); hi=max(3*s0,1.)
            gr=np.linspace(0,hi,25); fv=[f(x) for x in gr]; i=int(np.argmin(fv))
            r=minimize_scalar(f,bounds=(gr[max(i-1,0)],gr[min(i+1,24)]),method='bounded',options=dict(xatol=1e-9))
            return r.x if r.fun<f(0.) else 0.
        lo,hi=0.,4*s0+2
        for _ in range(26):
            md=(lo+hi)/2
            if bm(md)>1e-5: lo=md
            else: hi=md
        y0=(lo+hi)/2; N=10; th=np.cos(np.pi*(np.arange(N)+.5)/N); ys=y0*(1+th)/2
        ms=[bm(y) for y in ys]; cf=np.linalg.solve(Ch.chebvander(th,N-1),ms)
        mf=lambda y,cf=cf,y0=y0:0. if y>=y0 else max(0.,float(Ch.chebval(2*y/y0-1,cf)))
        if it>1 and abs(hist[-1]-hist[-2])<1e-12: break
    return hist[-1],mf,y0,hist
def rho2(a,c):
    b=1-a;lo,hi=1e-300,1.
    for _ in range(200):
        r=(lo+hi)/2
        if 2*a*a*r*(1-b*log(r))/(2-a+a*r*r)>a*a-c: hi=r
        else: lo=r
    return a+2*b*a*r/(2-a+a*r*r)
if __name__=='__main__':
    print('   a      c/a^2   g2(formula)  best call-gap(s)       best cool-off(s)        optimum g3     g3-cool    g3-gap    G      m(0) y* cutoffs u=y+m at y=0,y*/2,y*')
    for a in (.05,.2,.4,.5,.7,.9,.97):
        for f in (.02,.2,.5,.8,.97):
            c=f*a*a; sg,g_=best(a,c,'gap'); sc,gc=best(a,c,'cool'); go,mf,y0,h=optimal(a,c,sc)
            print(f'{a:5.2f} {f:6.2f} {rho2(a,c):.8f} {g_:.9f}({sg:.4f}) {gc:.9f}({sc:.4f}) {go:.10f} {go-gc:.3e} {go-g_:.3e} {1-(1-a)*c/a/a:.5f} {mf(0):.4f} {y0:.4f} {mf(0):.4f} {y0/2+mf(y0/2):.4f} {y0:.4f}',flush=True)

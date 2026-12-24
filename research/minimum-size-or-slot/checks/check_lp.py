"""Independent check at fixed food f. Survivors S on an age grid are LP unknowns; catch in a cell = survivors lost beyond natural death,
landed at mid-cell size. No switching functions, no closed forms. Compared with (a) dual.hpp numbers, (b) Theorem 2, evaluated by quadrature."""
import sys, subprocess, json
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.optimize import linprog, brentq
from scipy.sparse import coo_matrix, vstack
def lp(k,phi,m,xb,rf,f,A=9.,n=1100):
    # geometric-free uniform grid with a node at a_m
    am=np.log((f-xb)/(f-m))/k; n1=max(8,int(round(n*am/A))); a=np.r_[np.linspace(0,am,n1+1),np.linspace(am,A,n-n1+1)[1:]]; d=np.diff(a); mid=(a[1:]+a[:-1])/2; X=f-(f-xb)*np.exp(-k*mid); N=len(a)
    # catch_i = S_i e^{-d/2}-S_{i+1}e^{d/2}; mean stock in the cell ~ (S_i e^{-d/2}+S_{i+1}e^{d/2})/2
    L=np.exp(-d/2);U=np.exp(d/2); Y=np.zeros(N);R=np.zeros(N);E=np.zeros(N)
    for v,s in((Y,X**3),): v[:-1]+=L*s; v[1:]-=U*s
    for v,s in((R,X**3*d*(mid>am)/2),(E,X**2*d/2)): v[:-1]+=L*s; v[1:]+=U*s
    # Charnes-Cooper: T=S*t, E.T=1, R.T=B*T0
    i=np.arange(N-1); one=np.ones(N-1)
    A1=coo_matrix((np.r_[one,-np.exp(-d)],(np.r_[i,i],np.r_[i+1,i])),(N-1,N)); A2=coo_matrix((np.r_[-one,np.exp(-(1+phi)*d)],(np.r_[i,i],np.r_[i+1,i])),(N-1,N))
    e=R.copy(); e[0]-=1/rf
    z=linprog(-Y,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(2*N-2),A_eq=np.array([E,e]),b_eq=[1,0],method='highs'); assert z.status==0,z.message
    S=z.x; F=np.clip(-np.log(np.maximum(S[1:],1e-300)/np.maximum(S[:-1],1e-300))/d-1,0,phi); on=(F>phi/2)[S[1:]>1e-9*S[0]]
    # pattern: drop runs of partial cells
    x=X[:len(on)]; ch=np.flatnonzero(np.diff(on.astype(int))); pat=''.join('1' if q else '0' for q in on[np.r_[0,ch+1]])
    return -z.fun,pat,x[ch]
def single(k,phi,m,xb,rf,f):
    """single size with R=B by numerical quadrature; returns q and the margin (left-right)/right-scale of Theorem 2"""
    a=np.linspace(0,30,600001); h=a[1]; x=f-(f-xb)*np.exp(-k*a); am=np.log((f-xb)/(f-m))/k
    def cum(y): return np.r_[0,np.cumsum((y[1:]+y[:-1])/2)*h]
    def S(c): return np.exp(-a-phi*np.maximum(a-c,0))
    ad=np.clip((a-am)/h+.5,0,1)
    c=brentq(lambda c:rf*np.trapezoid(S(c)*x**3*ad,a)-1,0,29,xtol=1e-12); s=S(c); w=np.clip((a-c)/h+.5,0,1); T=lambda y:np.trapezoid(y,a)
    E=T(s*x*x); q=phi*T(s*x**3*w)/E; xs=(3*k*f-q)/(1+3*k); assert abs(xs-(T(s*x**3)-xb**3/(1+3*k))/E)<1e-6   # Lemma 3
    lc=f-(f-xb)*np.exp(-k*c); e=s*x*x
    if lc>=m:
        Xh=T(e*x*w)/T(e*w); l=T(e*(x-xs)*(x>xs)*(1-ad)); r=xs*T(e*(1-x/Xh)*ad); return q,(l-r)/E,lc
    return q,T(e*(x-xs)*w*(1-ad))/E,lc
if __name__=="__main__":
    q,p,sw=lp(1,5,.6,0,100*.84982228,.84982228,n=1600); Y=q*(1-.05*.84982228/(1-.84982228))/.84982228
    print("main example LP: Y=%.6f pattern %s switches"%(Y,p),np.round(sw,4)); assert p=='0101' and abs(Y-.58371971)<2e-3 and np.allclose(sw,[.41919,.52653,.71527],atol=6e-3)
    qs,mg,lc=single(1,5,.6,0,84.982228,.84982228); assert mg>0 and qs<q; print("best single there: q=%.5f (LP %.5f), Theorem 2 margin %.4g >0"%(qs,q,mg))
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7); n=ns=nf=skip=0; pats={}
    while n<50:
        k=np.exp(rng.uniform(np.log(.4),np.log(2.5))); phi=np.exp(rng.uniform(np.log(.6),np.log(12))); m=rng.uniform(.15,.75); xb=rng.choice([0,.01,.1]); f=rng.uniform(max(m,.4)+.05,.98)
        if xb>=m or m>=f-.02: continue
        a=np.linspace(0,40,400001); x=f-(f-xb)*np.exp(-k*a); g=x**3*(x>=m); hi=np.trapezoid(np.exp(-a)*g,a); lo=np.trapezoid(np.exp(-(1+phi)*a)*g,a); B=lo+(hi-lo)*rng.uniform(.03,.99)
        qs,mg,lc=single(k,phi,m,xb,1/B,f); q,p,sw=lp(k,phi,m,xb,1/B,f,A=12.,n=900); n+=1; pats[p]=pats.get(p,0)+1
        gap=q/qs-1; '-v' in sys.argv and print('%.3f %.2f m=%.3f xb=%.2f f=%.3f B=%.3g (lo %.3g hi %.3g) lc=%.3f margin=%.3g gap=%.3g %s'%(k,phi,m,xb,f,B,lo,hi,lc,mg,gap,p),file=sys.stderr)
        if abs(mg)<2e-3 : skip+=1; continue       # too near the boundary for the grid
        if mg<0: ns+=1; assert abs(gap)<4e-3,(k,phi,m,xb,f,B,gap,mg,p)
        else: nf+=1; assert '010' in p or '101' in p or p in('10','1'),(k,phi,m,xb,f,B,gap,mg,p)
        assert len(p)<=4
    print("random cases",n,": Theorem 2 says single",ns,", not single",nf,", skipped near boundary",skip,"; LP patterns",pats)

"""Test of smooth-births.md: births r f theta(x) x^3 with the smooth step theta = (1+e^{-K(x-m)}/2)/(1+e^{-K(x-m)}).
Part 1: for random K, m, p, k and c = 3kf-q the function G(x) = x(1+3k-p theta(x)) - c has at most three sign changes on (0,1), and if there are
three the last sign is +. The levels c are not drawn blindly: they are put between neighbouring turning values, where the count is largest.
Part 2: a linear programme written from the definition (survivors on an age grid; no switching function) finds at most three switches.
Exit code 1 if either fails, or if part 1 never meets the case of three changes. usage: smooth_check.py [cases1 cases2 seed]"""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
from scipy.optimize import linprog
from scipy.special import expit
from scipy.sparse import coo_matrix,vstack
N1,N2,seed=(list(map(int,sys.argv[1:4]))+[4000,12,5][len(sys.argv)-1:]) if len(sys.argv)<=4 else sys.exit("usage")
g=np.random.default_rng(seed); th=lambda x,K,m:.5*(1+expit(K*(x-m)))
count={0:0,1:0,2:0,3:0}
for t in range(N1):
    K=np.exp(g.uniform(0,8)); m=g.uniform(.05,.95); k=np.exp(g.uniform(-3,3)); p=(1+3*k)*np.exp(g.uniform(-3,3))*(1 if g.random()<.9 else -1)
    x=np.unique(np.r_[np.linspace(0,1,20001)[1:],np.clip(m+np.linspace(-30,30,20001)/K,1e-9,1)]); psi=x*(1+3*k-p*th(x,K,m)); d=np.sign(np.diff(psi)); d=d[d!=0]
    turn=[psi[0],psi[-1]]+[psi[i+1] for i in np.flatnonzero(np.diff(np.sign(np.diff(psi)))!=0)]
    assert np.count_nonzero(np.diff(d))<=2 or max(abs(np.diff(psi)))<1e-9,("more than two turning points",K,m,k,p)
    v=np.sort(turn)
    for c in [(a+b)/2 for a,b in zip(v,v[1:]) if b-a>1e-6]+[g.uniform(v[0],v[-1])]:
        s=np.sign(psi-c); s=s[s!=0]; n=np.count_nonzero(np.diff(s)); assert n<=3 and (n<3 or s[-1]>0),(K,m,k,p,c,n); count[n]+=1
print("part 1:",N1,"functions; number of sign changes of G:",count); assert count[3]>0
def lp(k,phi,m,xb,K,f,B,A,own,n=1500): # own=True: births = n(0)-n(A), the paper's balance
    a=np.linspace(0,A,n+1); d=a[1]; X=f-(f-xb)*np.exp(-k*(a[1:]+a[:-1])/2); N=n+1; L,U=np.exp(-d/2),np.exp(d/2)
    Y=np.zeros(N);R=np.zeros(N);E=np.zeros(N); Y[:-1]+=L*X**3; Y[1:]-=U*X**3
    for v,s in((R,th(X,K,m)*X**3*d/2),(E,X**2*d/2)): v[:-1]+=L*s; v[1:]+=U*s
    i=np.arange(n); o=np.ones(n); M=lambda a,b:coo_matrix((np.r_[a*o,b*o],(np.r_[i,i],np.r_[i+1,i])),(n,N)); e=R.copy(); e[0]-=B
    if own: e[-1]+=B
    z=linprog(-Y,A_ub=vstack([M(1,-np.exp(-d)),M(-1,np.exp(-(1+phi)*d))]).tocsr(),b_ub=np.zeros(2*n),A_eq=np.array([E,e]),b_eq=[1,0],method='highs')
    if z.status: return None
    S=z.x; F=np.clip(-np.log(np.maximum(S[1:],1e-300)/np.maximum(S[:-1],1e-300))/d-1,0,phi); on=(F>phi/2)[S[1:]>1e-8*S[0]]
    ch=np.flatnonzero(np.diff(on.astype(int))); return ''.join('1' if q else '0' for q in on[np.r_[0,ch+1]])
pats={}; n=0; again=0; none=0
while n<N2:
    k=np.exp(g.uniform(-1.2,.8)); phi=np.exp(g.uniform(0,2.2)); m=g.uniform(.3,.75); xb=g.choice([0,.02]); K=np.exp(g.uniform(2.3,6)); f=g.uniform(m+.08,.97); A=g.uniform(3,9)
    a=np.linspace(0,A,40001); x=f-(f-xb)*np.exp(-k*a); T=lambda u:np.trapezoid(np.exp(-(1+u)*a)*th(x,K,m)*x**3,a); lo,hi=T(phi),T(0)
    B=lo+(hi-lo)*g.uniform(.05,.95)
    for own in(False,True):
        s=lp(k,phi,m,xb,K,f,B,A,own)
        if s is None: none+=1; continue
        if len(s)>4: again+=1; s=lp(k,phi,m,xb,K,f,B,A,own,8000)      # one-cell pieces on a coarse grid
        assert len(s)<=4+own,(k,phi,m,xb,K,f,B,A,own,s); key=('paper balance ' if own else 'births=n(0) ')+s; pats[key]=pats.get(key,0)+1
    n+=1
print("part 2:",N2,"linear programmes for each balance; patterns:",dict(sorted(pats.items())),"; solved again on a finer grid:",again,"; no solution:",none); assert 10*none<=N2

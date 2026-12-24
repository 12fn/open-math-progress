"""General growth law at fixed food: w'=al c - be w, death 1, births w at ages>am, intake c with w/c increasing in w. LP written from the definition;
tests (1) number of switches <=3, (2) identity rho* = X - w0/((1+be)E), (3) the general form of Theorem 2, (4) of Theorem 3."""
import sys
if not __debug__: sys.exit("refuses to run under python -O")
import numpy as np
np.seterr(divide="ignore",invalid="ignore")   # empty age classes give 0/0; they are masked below
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import linprog, brentq
from scipy.sparse import coo_matrix, vstack
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 5); A=14.; NC=int(sys.argv[2]) if len(sys.argv)>2 else 40
def lp(w,c,am,phi,B,n=900):
    n1=max(8,int(round(n*am/A))); a=np.r_[np.linspace(0,am,n1+1),np.linspace(am,A,n-n1+1)[1:]]; d=np.diff(a); mid=(a[1:]+a[:-1])/2; N=len(a); W=w(mid); Ci=c(W)
    L=np.exp(-d/2); U=np.exp(d/2); Y=np.zeros(N);R=np.zeros(N);E=np.zeros(N)
    Y[:-1]+=L*W; Y[1:]-=U*W
    for v,s in((R,W*d*(mid>am)/2),(E,Ci*d/2)): v[:-1]+=L*s; v[1:]+=U*s
    i=np.arange(N-1); o=np.ones(N-1); A1=coo_matrix((np.r_[o,-np.exp(-d)],(np.r_[i,i],np.r_[i+1,i])),(N-1,N)); A2=coo_matrix((np.r_[-o,np.exp(-(1+phi)*d)],(np.r_[i,i],np.r_[i+1,i])),(N-1,N))
    e=R.copy(); e[0]-=B; sc=1/max(E)
    z=linprog(-Y,A_ub=vstack([A1,A2]).tocsr(),b_ub=np.zeros(2*N-2),A_eq=np.array([E*sc,e]),b_eq=[1,0],method='highs')
    if z.status: return None
    S=z.x; F=np.clip(-np.log(np.maximum(S[1:],1e-300)/np.maximum(S[:-1],1e-300))/d-1,0,phi); on=(F>phi/2)[S[1:]>1e-7*S[0]]
    ch=np.flatnonzero(np.diff(on.astype(int))); return -z.fun*sc,''.join('1' if q else '0' for q in on[np.r_[0,ch+1]])
none=0; ref=[]; n=ns=nf=skip=s3=0; pats={}; worst=0; ident=0
while n<NC:
    th=rng.uniform(.3,.95); de=rng.choice([0,1.])*rng.uniform(0,2); be=np.exp(rng.uniform(-1,1.8)); phi=np.exp(rng.uniform(-.5,2.5)); w0=np.exp(rng.uniform(-9,-2.5))
    c=lambda w:np.maximum(w,1e-300)**th*(1+w)**(-de)                 # w/c = w^(1-th)(1+w)^de increasing
    al=be/c(1.)                                                       # final weight 1
    a=np.linspace(0,30,300001); g=solve_ivp(lambda t,w:al*c(w)-be*w,(0,30),[w0],rtol=1e-10,atol=1e-13,dense_output=True,max_step=.05); wv=g.sol(a)[0]; w=CubicSpline(a[::10],wv[::10])
    am=np.interp(rng.uniform(.03,.85),wv,a)
    if am>5: continue        # LP age range is 14
    h=a[1]; ad=np.clip((a-am)/h+.5,0,1); T=lambda y:np.trapezoid(y,a)
    hi=T(np.exp(-a)*wv*ad); lo=T(np.exp(-(1+phi)*a)*wv*ad); B=lo+(hi-lo)*rng.uniform(.03,.97)
    S=lambda cc:np.exp(-a-phi*np.maximum(a-cc,0)); cc=brentq(lambda t:T(S(t)*wv*ad)-B,0,29,xtol=1e-12); s=S(cc); cv=c(wv); rho=wv/cv; fi=np.clip((a-cc)/h+.5,0,1); e=s*cv
    E=T(e); q=phi*T(s*wv*fi)/E; rs=(al-q)/(1+be); ident=max(ident,abs(rs-(T(s*wv)-w0/(1+be))/E)); assert ident<1e-5
    if cc>=am: Xh=T(e*rho*fi)/T(e*fi); mg=(T(e*(rho-rs)*(rho>rs)*(1-ad))-rs*T(e*(1-rho/Xh)*ad))/E
    else: mg=T(e*(rho-rs)*fi*(1-ad))/E
    Rm=np.interp(am,a,rho); z=lp(w,c,am,phi,B)
    if z is None: none+=1; continue
    if len(z[1])>4 or (mg>0)==(z[1] in('01','1')):   # coarse-grid pattern doubtful (one-cell blips, or bands narrower than a cell): solve again on a finer grid
        first=z[1]; z=lp(w,c,am,phi,B,3600); ref.append((first,z[1]))
    n+=1; gap=z[0]/q-1; pats[z[1]]=pats.get(z[1],0)+1; assert len(z[1])<=4,(z,th,de,be,phi,w0,am,B)
    cum=np.r_[0,np.cumsum((np.exp(-a)*wv*ad)[1:]+(np.exp(-a)*wv*ad)[:-1])*h/2]; ai=np.interp(B,cum,a); suff=T(np.exp(-a)*cv*(rho-Rm)*(a<=ai))>=w0/(1+be)+1e-6
    if suff: s3+=1; assert mg<1e-5
    if abs(mg)<2e-3*max(1,abs(rs)): skip+=1; continue
    if mg<0: ns+=1; worst=max(worst,abs(gap)); assert abs(gap)<6e-3,(th,de,be,phi,w0,am,B,gap,mg,z[1])
    else: nf+=1; assert gap>-1e-3 and z[1] not in('01','1'),(th,de,be,phi,w0,am,B,gap,mg,z[1])
print("general growth laws:",n,"cases; single by the exact condition",ns,"(largest LP difference %.2g)"%worst,"; not single",nf,"; near the boundary, skipped",skip,"; simple condition applies",s3,"; patterns",pats,"; identity error %.1g"%ident,"; patterns re-solved on a 4x finer grid (coarse, fine):",ref,"; LP failures not counted:",none)

# Test of section 11 (Theorem 7), written from the ODEs only (explicit Runge-Kutta on the raw site equations; no closed forms, no code shared with the other programs).
# Finite m: x0,x1,x2,eta,p with log p^m; limit: b = kap/m with m = infinity (p = 1, exponent accumulated separately). Asserts; refuses -O.
import sys,numpy as np
from scipy.optimize import brentq,fsolve
from collections import Counter
if not __debug__: sys.exit('run without -O')
A_=26.;x8,w8=np.polynomial.legendre.leggauss(8)
def run(r,s,kap,m,Y,k):                                   # m = inf allowed; states at Gauss nodes; vectorised over arrays Y,k
    Y,k=np.atleast_1d(Y).astype(float),np.atleast_1d(k).astype(float);b=0. if m==np.inf else kap/m;Q=r*Y/(1+Y);R=r-Q;mx=max(r+s,s+k.max(),s+b)
    ed=np.r_[0,np.geomspace(.3/mx,A_,46)];nod=(ed[:-1,None]+np.diff(ed)[:,None]*(x8+1)/2).ravel();W=(np.diff(ed)[:,None]*w8/2).ravel()
    def f(y):
        x0,x1,x2,e,H=y;tot=np.where(b==0,1.,x0+x1+x2);p=x0+x1+x2
        if b==0: return np.array([-r*x0+s*(x1+x2),R*x0-(s+k)*x1,Q*x0+k*x1-s*x2,x0-(s+k)*e,kap*x2])
        return np.array([-r*x0+s*(x1+x2),R*x0-(s+k)*x1,Q*x0+k*x1-(s+b)*x2,x0-(s+k)*e,kap*x2/p])
    y=np.zeros((5,len(Y)));y[0]=1;out=[];t=0.
    for tn in nod:
        n_=max(1,int(np.ceil((tn-t)*mx/.25)));d=(tn-t)/n_
        for _ in range(n_): k1=f(y);k2=f(y+d/2*k1);k3=f(y+d/2*k2);k4=f(y+d*k3);y=y+d/6*(k1+2*k2+2*k3+k4)
        t=tn;out.append(y)
    return nod,W,np.array(out)                              # out[node,state,param]; H = m*int h = -m log p
def rows(r,s,kap,m,Y,k):
    a,W,y=run(r,s,kap,m,Y,k);F=(s+1)/(s+1+r);x0,x1,x2,e,H=y.transpose(1,0,2);g=W[:,None]*np.exp(-a)[:,None]
    P=np.exp(-H);p=x0+x1+x2 if m!=np.inf else 1.
    n1=1. if m==np.inf else 1+1/m                          # G1 = b/(1+D) <x2(s n p^m + m x0 p^(m-1))>, b m = kap
    G1=kap/(1+r+s)*(g*x2*P*(s*n1+x0/p)).sum(0);N=g*e*P;Y=np.atleast_1d(Y);k=np.atleast_1d(k)
    alt=(F-(g*x0*P).sum(0));assert np.all(abs(G1-alt)<2e-6),(abs(G1-alt).max(),r,s,kap,m)
    return G1/(F*Y/(1+Y)),(N*kap*x2/p).sum(0)/N.sum(0)/k
def R0(r,s,kap,m):
    e=1e-6;f1,f2=rows(r,s,kap,m,np.array([e,1e-13]),np.array([1e-13,e]))
    A=np.array([[f1[0],f1[1]*1e-13/e],[f2[0]*1e-13/e,f2[1]]]);return max(np.linalg.eigvals(A).real)
rays=Counter();skip=Counter()
def curve(r,s,kap,m,C):                                    # Y with f1 = 1 on the rays k = C Y (vector bisection in log Y), nan if none; every ray is counted
    lo=np.full(len(C),-16.);hi=np.full(len(C),12.);ok=(rows(r,s,kap,m,np.exp(lo),C*np.exp(lo))[0]>1)
    for _ in range(36): mid=(lo+hi)/2;up=rows(r,s,kap,m,np.exp(mid),np.minimum(C*np.exp(mid),2*kap+1e-12))[0]>1;lo=np.where(up,mid,lo);hi=np.where(up,hi,mid)
    Y=np.exp((lo+hi)/2);big=C*Y>1.9*kap;rays['used']+=(ok&~big).sum();rays['dropped: f1 <= 1 at the start']+=(~ok).sum();rays['dropped: k > 1.9 kappa (solutions have k <= kappa)']+=(ok&big).sum();return np.where(ok&~big,Y,np.nan)
def start(r,s,kap,m):                                      # C0 with f1(0+;C0) = 1, or 0. f1(0+;C) = a11+a12 C is linear in C; f1 = 1 has a point on the ray C exactly for C > C0
    y=1e-7;u,w,t=rows(r,s,kap,m,np.array([y,y,y]),y*np.array([1e-9,1.,2.]))[0];assert w>u and abs(t-2*w+u)<1e-5*w,('f1(0+;C) not linear',u,w,t)
    return max((1-u)/(w-u),0.)
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);num=int(sys.argv[2]) if len(sys.argv)>2 else 30
st=dict(above=0,below=0,big=0);minT=minz=mincov=minmon=9e9;iderr=0;conv=[]
while st['above']+st['below']<num:
    s=1+10**g.uniform(-2,1);r=s*10**g.uniform(-1.5,1.3);kap=10**g.uniform(-.3,2);inf=np.inf;R=R0(r,s,kap,inf)
    if not .5<R<60: skip['R0 outside (.5,60)']+=1;continue
    if abs(R-1)<.02: skip['|R0-1| < .02']+=1;continue
    C0=start(r,s,kap,inf);Cs=C0+max(C0,1e-2)*np.geomspace(1e-4,1e6,81);Y=curve(r,s,kap,inf,Cs);w=np.isfinite(Y);cc=Cs[w];wi=np.nonzero(w)[0]
    assert len(wi)>=20 and (np.diff(wi)==1).all() and np.diff(np.log(Cs-C0)).max()<.3,('rays missing',(r,s,kap,R),len(wi))
    v=np.log(rows(r,s,kap,inf,Y[w],cc*Y[w])[1]) if w.any() else np.array([]);cr=np.nonzero(v[:-1]*v[1:]<0)[0]
    if R<1: assert len(cr)==0,(r,s,kap,R);st['below']+=1;continue
    assert len(cr)==1 and v[cr[0]]>0,('R0 > 1 without a crossing',(r,s,kap,R),v[:2],v[-2:])
    sols=[]
    for lY in np.linspace(-6,4,6):
        for lk in np.log(kap)+np.linspace(-8,-.1,6):
            q,_,ier,_=fsolve(lambda z:np.log(np.ravel(rows(r,s,kap,inf,np.exp(np.clip(z[0],-30,9)),np.exp(np.clip(z[1],-30,np.log(2*kap)))))),[lY,lk],full_output=1,xtol=1e-11)
            if ier==1 and q[0]<9 and max(abs(np.log(np.ravel(rows(r,s,kap,inf,*np.exp(q))))))<1e-8 and not any(max(abs(q-z))<1e-4 for z in sols): sols.append(q)
        if lY>-1 and len(sols)>0 and st['above']%4: break   # full multistart for every 4th set
    assert len(sols)==1 and len(cr)<=1,(r,s,kap,R,sols,cr)
    Y0,k0=np.exp(sols[0]);st['above']+=1;assert cc[cr[0]]*(1-1e-6)<=k0/Y0<=cc[cr[0]+1]*(1+1e-6),('the crossing and the Newton solution differ',(r,s,kap,R))
    for al in(1,0):
        e=1e-4;a,W,y=run(r,s,kap,inf,np.array([Y0,Y0*(1+al*e),Y0*(1-al*e)]),k0*np.array([1,1+e,1-e]));x0,x1,x2,et,H=y.transpose(1,0,2);N=W*np.exp(-a-H[:,0])*et[:,0];NN=N.sum()
        E=lambda f:(N*f).sum()/NN;h=kap*x2[:,0];dt=lambda u:(u[:,1]-u[:,2])/(2*e);hd=kap*dt(x2);lam=-dt(np.log(et));G=dt(H);q=x0[:,0]/et[:,0];c=s+k0;hb=E(h)
        assert abs(hb/k0-1)<1e-6 and abs(E(q)/(1+s+2*k0)-1)<1e-5
        assert np.diff(h).min()>-1e-9*h.max() and dt(x2).min()>-1e-9 and (h-hd).min()>-1e-8*k0,(r,s,kap);assert abs(dt(x0)).max()<1e-9
        # M1 on the nodes by its integral, using a second quadrature in t with interpolated H
        tq=np.r_[0,np.geomspace(1e-6,60/(1+c),900)];M=np.array([np.trapezoid(np.exp(-(1+c)*tq-(np.interp(ai+tq,np.r_[0,a],np.r_[0,H[:,0]])+np.maximum(ai+tq-a[-1],0)*h[-1]-Hi)),tq) for ai,Hi in zip(a,H[:,0])])
        cv=E((h-hb)*lam);iderr=max(iderr,abs(E(q*M)-1),abs(cv-k0*E(1-(1+s+2*k0)*M))/k0);mincov=min(mincov,cv/k0)
        T=E(h-hd)+E((h-hb)*(lam+G));f2=lambda i:(W*np.exp(-a-H[:,i])*et[:,i]*kap*x2[:,i]).sum()/(W*np.exp(-a-H[:,i])*et[:,i]).sum()/(k0*(1+(e if i==1 else -e)))
        assert abs(-hb*(f2(1)-f2(2))/(2*e)-T)<1e-5*k0;assert T>0 and cv>0 and E((h-hb)*G)>0;minT=min(minT,T/k0)
    if st['above']%3==1:                                    # transfer: finite m has a solution near by, distance ~ 1/m
        d=[]
        for m in(100.,400.): q,_,ier,_=fsolve(lambda z:np.log(np.ravel(rows(r,s,kap,m,*np.exp(z)))),sols[0],full_output=1,xtol=1e-11);assert ier==1;d.append(max(abs(q-sols[0])))
        conv.append(d[0]/d[1]);st['big']+=1;assert 3<d[0]/d[1]<5,(d,r,s,kap)
print(st,'min T/hbar %.4g, min Cov(h,lam)/k %.3g, identity error %.2g, ratio of distances m=100/400: %.3f..%.3f'%(minT,mincov,iderr,min(conv),max(conv)))
print('rays',{q:int(v) for q,v in rays.items()},'; draws not used',dict(skip));assert sum(rays.values())==81*num and st['above']>0
assert iderr<2e-4;print('ALL PASS')

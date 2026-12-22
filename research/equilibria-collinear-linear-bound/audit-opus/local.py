# (89), (2)-(87) with adversarial masses, (65), (47), (81)-mark identity
import numpy as np, mpmath as mp, math
from scipy.optimize import nnls
rng=np.random.default_rng(4)
# (89)
worst=1e99;wm=0
for t in range(4000):
    co=(rng.normal(size=6)+1j*rng.normal(size=6))*np.exp(rng.uniform(-3,3,6)); pol=np.polynomial.Polynomial(co)
    d1,d2,d3=pol.deriv(),pol.deriv(2),pol.deriv(3); h=10**rng.uniform(-3,0); z=complex(rng.uniform(-1,1),rng.uniform(0,1)); h20=10**rng.uniform(-12,0)
    def W(z,v):
        H,a,b=pol(z),d1(z),d2(z); return np.array([h20,H*H,v*H*a,v*v*a*a,v*v*H*b])
    v=h+z.imag;Q=W(z,v);H,a,b,c=pol(z),d1(z),d2(z),d3(z);Qp=np.array([0,2*H*a,v*(a*a+H*b),2*v*v*a*b,v*v*(a*b+H*c)])
    n2=np.vdot(Q,Q).real;E=(np.vdot(Qp,Qp).real*n2-abs(np.vdot(Q,Qp))**2)/n2**2
    N=np.array([0,0,1,2,2.]);m=(N*abs(Q)**2).sum()/n2
    # analytic Laplacian
    dm=[2*(np.vdot(Q,(N-m)*Qp*u)/n2).real for u in (1,1j)]
    lap=2*E+2*dm[1]/v+2*((N-m)**2*abs(Q)**2).sum()/n2/v**2-m/v**2
    P=lambda z:math.log(np.linalg.norm(W(z,h+z.imag))); e=1e-4*v
    num=(P(z+e)+P(z-e)+P(z+1j*e)+P(z-1j*e)-4*P(z))/e**2
    if t<200 : wm=max(wm,abs(num-lap)/(1+abs(lap)+1/v**2))
    C=4;worst=min(worst,(lap-(E-(C*C+2)/v**2))*v*v)
print('(89): Laplacian formula vs finite differences rel err',wm,'; min of v^2*(Lap P -[E-(C^2+2)/v^2]) with C=4:',worst,'(>=0 required)')
# (87): sites with |x'-a|>=h ; choose POSITIVE masses to minimise sup over B(z0,d/5) of |K+affine bg|, normalised M0=1
print('(87) adversarial NNLS: d/h, log(sup/M0), log(sup/M0)*h/d')
for ratio in (1,2,3,4,6,8):
    h=1.;d=ratio*h;best=0
    for sp in (.25,.5,1.,1.5,2.):
        a=np.concatenate([np.arange(h,40*d,sp),-np.arange(h,40*d,sp)]) # x'=0
        th=np.linspace(0,2*np.pi,48,endpoint=False);z=1j*d+d/5*np.exp(1j*th)
        G=(z[:,None]-a[None,:]+0j)**-2.5; M=abs(1j*d-a)**-2.5
        X=G/M; # variables m*M summing to 1
        bg=np.stack([np.ones_like(z)*c for c in (1,-1,1j,-1j)],1) # allow arbitrary constant background too
        F=np.concatenate([X,bg],1);big=1e-9
        A=np.vstack([F.real,F.imag,big*0*F.real[:1]+np.concatenate([np.ones(len(a)),np.zeros(4)])*1e3]);b=np.zeros(A.shape[0]);b[-1]=1e3
        s,_=nnls(A,b,maxiter=20000);sup=abs(F@s).max()/s[:len(a)].sum();best=min(best,math.log(sup))
    print(f'  {ratio} {best:.2f} {best/ratio:.2f}')
# bisector lower bound at z'=x'+i eps0 h
mn=9
for t in range(20000):
    k=rng.integers(1,8);a=rng.choice([-1,1],k)*(1+rng.exponential(3,k));m=rng.exponential(1,k);z=0.05j
    K=(m*(z-a+0j)**-2.5).sum();mn=min(mn,((1j*K)*np.conj((1+1j)/2**.5)).real/(m*abs(a)**-2.5).sum())
print('(2) min bisector projection of iK(z\')/M\':',mn)
# (65): one small site near X~1, limiting atom at infinity or at p
mp.mp.dps=700
print('(65),(47): beta, nu, tau/beta^1.5, s sqrt(q)/tau, max(Im F1+beta/2+kappa|Im w|)/beta over wall')
for pat in (mp.mpf(10)**400,mp.mpf(-1)):
  for lb in (4,20,60,150):
    for nc in (1,.1):
        beta=mp.mpf(10)**-lb;kap=1-beta;nu=beta*nc;g=lambda a:(1+a*a)**1.5
        site=mp.mpf(1);l1=nu/g(site);l0=1-l1
        S0=lambda x,y,a:((1+a*a)/((x-a)**2+y*y))**1.5
        def F(x,y):
            P=kap*x;S=0
            for a,l in ((pat,l0),(site,l1)):
                Kk=S0(x,y,a)
                P+=l*(((a-x)*Kk-a) if abs(a)<1e30 else 2*x);S+=l*(Kk if abs(a)<1e30 else 1)
            return P,kap*y+beta-y*S
        fld=lambda x:F(x,mp.mpf(0))[0]+0
        ff=3*site if abs(pat)>1e30 else (site-pat)*(1-(1+pat*pat)**1.5/abs(site-pat)**3)
        r=mp.sqrt(nu/abs(ff)); x0=site+ (r if ff>0 else -r); S1=nu/r**3; y0=beta/S1
        try: x,y=mp.findroot(lambda x,y:list(F(x,y)),(x0,y0),tol=mp.mpf(10)**-1200,maxsteps=60,verify=False)
        except Exception as e: print('  nofind',e);continue
        if y<=0 or abs(F(x,y)[0])>1e-20*beta: print('  bad root',lb,nc);continue
        s=y**mp.mpf('.97');q=y**mp.mpf('.1');w=mp.mpc(-1.3 if abs(pat)>1e30 else 0.0,-mp.mpf(10)**-650)
        def Im1(z):
            tot=kap*w-1j*beta
            for a,l in ((pat,l0),(site,l1)):
                tot-= l*((3*z+w)*-.5) if False else 0
                if abs(a)>1e30: tot+=l*(3*z+w)/2
                else: tot-=l*(g(a)*mp.exp(-1.5*mp.log(z-a))*mp.exp(-.5*mp.log(w-a))+a)
            return tot.imag+beta/2+kap*abs(w.imag)
        # atom at infinity contributes Im(3z+w)/2 >0 in z: included honestly
        e=mp.mpf('.05');mx=max(Im1(mp.mpc(x+cx*s,cy*s)) for cx in (-5,-2,0,1,5) for cy in (e,1,5))/beta
        print('  p=',('inf' if abs(pat)>1e30 else -1),'beta=1e-%d'%lb,nc,mp.nstr(y/beta**1.5,5),mp.nstr(s*mp.sqrt(q)/y,5),mp.nstr(mx,5))

# Checks proof.md section 13 (Theorem 9), from the site equations by matrix exponentials with an exact derivative block. r > s, random rates; real m from m E_N[h] = k.
# The estimates of 13.3-13.4 are tested under their real hypothesis h* <= k/26 (not under n >= N0 = 3*10^15, which no run can reach). Constants of 13.2 are only recorded. Asserts; refuses -O.
import sys,numpy as np,sympy as sp
from scipy.linalg import expm
from collections import Counter
if not __debug__: sys.exit('run without -O')
def identities():
    r,s,b,k,Q,u0,v,t,al=sp.symbols('r s b k Q u0 v t al');R=r-Q;u1=1-u0-v;h=b*v;P1=R*u0-(k-r)*u1
    zero=lambda e: sp.expand(sp.together(e).as_numer_denom()[0])==0
    up=s-(r+s-h)*u0;u1p=R*u0-(s+k-h)*u1;vp=Q*u0+k*u1-(s+b-h)*v
    assert zero(up+u1p+vp) and zero(R*up-(k-r)*u1p-(R*s-(s+k-h)*P1))
    assert zero(k*P1/v+((b+k-r-h)/2)**2-(k-Q)*b*u0-(P1*(k-h)/v+(k-r-b+h)**2/4))
    # dotted system, th = al R/r, derivative of site equations along the ray; y0 = u0dot/u0, tau = vdot/u0
    U,W=sp.symbols('U W');th=al*R/r;y1=-U-W                   # U = u0dot, W = vdot, u1dot = -U-W
    # scaled site rows: x0' = -r x0+s p, x1' = R x0-(s+k)x1, x2' = Q x0+k x1-(s+b)x2; R -> R-th Q, Q -> Q+th Q, k -> 2k in the derivative
    hd=b*W;Ud=-(r+s-h)*U+hd*u0;Wd=th*Q*u0+k*u1+Q*U+k*y1-(s+b-h)*W+hd*v
    tau=W/u0;y0=U/u0;N1=th*Q+k*u1/u0-(k-Q)*y0;sg=s/u0
    dt=Wd/u0-W*up/u0**2;assert zero(dt-(-(b+k-r-h+sg)*tau+N1))
    dN=k*(u1p/u0-u1*up/u0**2)-(k-Q)*(Ud/u0-U*up/u0**2);assert zero(dN-(-sg*N1+sg*th*Q+k*P1/u0-(k-Q)*b*u0*tau))
identities();print('identities exact');err=Counter()
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);num=int(sys.argv[2]) if len(sys.argv)>2 else 300;cnt=Counter();ext={}
def low(nm,val,P):
    assert np.isfinite(val),(nm,'not finite',P)
    if nm not in ext or val<ext[nm][0]: ext[nm]=(float(val),P)
def run(r,s,b,Q,k,al):
    R=r-Q;th=al*R/r;sc=r+s+b+k;P_=tuple(float('%.6g'%q) for q in(r,s,b,Q,k,al))
    V=np.array([[-r,s,s,0],[R,-(s+k),0,0],[Q,k,-(s+b),0],[1,0,0,-(s+k)]],float);W=np.array([[0,0,0,0],[-th*Q,-k,0,0],[th*Q,k,0,0],[0,0,0,-k]],float)
    la=np.linspace(np.log(1e-6/sc),np.log(45.),1401);a=np.exp(la);Z=expm(a[:,None,None]*np.block([[V,np.zeros((4,4))],[W,V]])[None])[:,:,0];x=Z[:,:4];xd=Z[:,4:]
    p=x[:,:3].sum(1);pd=xd[:,:3].sum(1);good=(p>1e-9)&(x[:,3]>0);a,la,x,xd,p,pd=(q[good] for q in(a,la,x,xd,p,pd))
    u0,u1,v=x[:,0]/p,x[:,1]/p,x[:,2]/p;h=b*v;u0d=xd[:,0]/p-u0*pd/p;vd=xd[:,2]/p-v*pd/p;z=v-vd;G=-pd/p;lam=-xd[:,3]/x[:,3]
    H=-np.linalg.eigvals(V[:3,:3]).real.max()
    if H<1e-6*sc: return cnt.update(['skipped: h_inf below eigenvalue accuracy'])
    wt=np.gradient(la)*a*np.exp(-a)*x[:,3];lp=np.log(p);hs=max(h.max(),H)
    def hb(m): N=wt*np.exp(m*lp);return (N*h).sum()/N.sum()
    lo,hi=2.,1e6
    if hb(lo)*lo>k or hb(hi)*hi<k: return cnt.update(['no m in [2,1e6]'])
    for _ in range(80):
        m=(lo*hi)**.5
        if m*hb(m)<k: lo=m
        else: hi=m
    N=wt*np.exp(m*lp);N/=N.sum();E=lambda f:(N*f).sum();hbar=E(h)
    if E(1.*(a>40))>1e-9 or N[:3].sum()>1e-6: return cnt.update(['grid does not cover N'])
    # identities at m E_N[h] = k: (0.2), and (11.1) before simplification, B E[lam] = E[k+L q]-m E[h lam], L = -x0dot/x0; every 10th set: derivative block against differences in (Q,k)
    q0=x[:,0]/x[:,3];L0=-xd[:,0]/x[:,0];e1=E(q0)/(s+1+2*k)-1;e2=((1+s+k)*E(lam)+m*E(h*lam)-E(k+L0*q0))/E(k+abs(L0)*q0+(1+s+k)*abs(lam));assert abs(e1)<5e-3 and abs(e2)<5e-3,('identities',P_,e1,e2);err['E[q]']=max(err['E[q]'],abs(e1));err['E[lam]']=max(err['E[lam]'],abs(e2))
    if n%10==0:
        cnt['derivative block compared']+=1;Yr=Q/R;dd=1e-4
        def st(e): Qe=r*Yr*(1+al*e)/(1+Yr*(1+al*e));Ve=np.array([[-r,s,s,0],[r-Qe,-(s+k*(1+e)),0,0],[Qe,k*(1+e),-(s+b),0],[1,0,0,-(s+k*(1+e))]]);return expm(aa[:,None,None]*Ve)[:,:,0]
        aa=np.array([.3,1,4])/sc;fd=(st(dd)-st(-dd))/(2*dd);ex_=expm(aa[:,None,None]*np.block([[V,np.zeros((4,4))],[W,V]])[None])[:,4:,0];assert (abs(fd-ex_)<=1e-5*abs(ex_).max(0)+3e-11).all(),('derivative block',P_)
    # 13.2
    kq=min(s+k,r);Y=a+m*np.concatenate([[0],np.cumsum((h[1:]+h[:-1])/2*np.diff(a))]);a1=np.interp(1,Y,a);a3=min(a1,1/kq);pr=E(1.*(a>=a3/2));low('P_N(a>=a3/2)',pr,P_);assert pr>.11,('13.2',P_)
    if Q>=k:
        cnt['Q>=k']+=1;low('k/(m h*)  Q>=k',k/(m*hs),P_);low('a1/ts  Q>=k',a1*(s+b+k),P_);assert a1*(s+b+k)>1/18,('(i)',P_)
        assert u0d.min()>-1e-7 and (vd/v).min()>-1e-6,('signs, Q>=k',P_);assert hbar<=H*(1+1e-6),('12.2 hbar <= H',P_)
        if hs<=k/2:
            cnt['Q>=k, h*<=k/2']+=1;low('z/v  Q>=k, h*<=k/2',(z/v).min(),P_);assert (z/v).min()>-1e-6,('12.7 z >= 0',P_);T=b*E(z)+E((h-hbar)*(lam+m*G));low('T/E[h-hdot]  Q>=k, h*<=k/2',T/(b*E(z)),P_);assert T>0,('T, Q>=k',P_)
        return
    low('k^3/(m h*^3)  Q<k',(k/hs)**3/m,P_);low('h/(h* min(1,(kq a)^2))  Q<k',(h/np.minimum(1,(kq*a)**2)).min()/hs,P_)
    cm=np.maximum.accumulate(h);low('h/running max  Q<k',(h/cm).min(),P_)
    D=r+s;ub=s/(D-H);P=b-H;K=k-H;w=r-H;A=s+(P+K+w)/2;y1=s*H/w;nu2=P*K-s*H;om2=nu2-(P+K-w)**2/4;ee=b*Q/H-A-H;M2=om2+ee*ee;S=sc
    assert abs(nu2-b*(k-Q)*ub)<=1e-5*S*S and w>0 and P>0 and K>0,('13.1 size',P_)
    if M2>1e-6*S*S: assert abs(M2-nu2*(P-y1)*(K-y1)/y1**2)<=1e-3*M2+1e-6*S*S and y1<min(P,K)*(1+1e-6) and 2*ee<min(w,y1)*(1+1e-6)+1e-7*S,('M1',P_)
    assert A*A>=3*om2*(1-1e-9) and om2<=2*A*min(K,P)*(1+1e-9) and om2<=A*w*(1+1e-9),('om',P_);assert (-lp<=H*a*(1+1e-6)+1e-10).all(),('p>=e^-Ha',P_)
    assert hs<=1.25*H and (h>=.75*cm*(1-1e-9)).all(),('h*',P_)
    f=h-H;up_=np.where(f>=0)[0]
    if len(up_): assert (h[up_[0]:]>=.99*H).all(),('dip',P_)
    cnt['Q<k, 13.1-13.2 only']+=1
    if hs>k/26: return
    cnt['Q<k, h*<=k/26']+=1;dl1=1-th;tol=1e-7;P1=R*u0-(k-r)*u1;low('P1 b/(w(P-y1))',(P1*b/(w*(P-y1))).min() if P-y1>1e-6*S else 9,P_)
    assert (P1>=.96*w*(P-y1)/b-1e-7*S).all(),('P1',P_);dl=(cm-h)/2;rhs=P1*(k-h)/v+(k-r-b+h)**2/4;j=dl>1e-8*H
    if j.any(): cnt['  not monotone h']+=1;low('(13.4) rhs/dl^2',(rhs[j]/dl[j]**2).min(),P_)
    assert (rhs+1e-9*S*S>=dl**2).all(),('13.4',P_);assert (rhs+1e-7*S*S>=.7*w*(P-y1)*K/H).all(),('right side of (13.4)',P_)
    if w*(P-y1)*K/H>1e-5*S*S: cnt['  right side of (13.4) above rounding']+=1
    assert u0d.min()>-tol and (vd/v).min()>-1e-6 and (z/v).min()>-1e-6,('signs',P_)
    ta=vd/u0;N1=th*Q+k*u1/u0-(k-Q)*u0d/u0;ch=(b+k-r-h)/2-dl;assert (N1-ch*ta>=-1e-6*S*(abs(ta)+1e-6)).all(),('barrier',P_,((N1-ch*ta)/S).min())
    assert hbar<=H*(1+1e-7),('hbar',P_);T=b*E(z)+E((h-hbar)*(lam+m*G));low('T/E[h-hdot]',T/(b*E(z)),P_);assert T>0,('T',P_)
    assert H<=K/25*(1+1e-6) and (M2<=1e-6*S*S or ee<=A/10*(1+1e-6)+1e-7*S),('13.3 sizes',P_)   # ee <= A/10 is claimed only for M1^2 > 0
    if om2>1e-7*S*S:
        cnt['  complex pair']+=1;om=om2**.5;M1=M2**.5;ph=np.arctan2(om,ee);a_=ph/om;a2=a_+np.pi/om;B2=M1*np.exp(-A*a2)/(np.e*A);assert M1<=(.59 if ee>0 else 1.25)*A*(1+1e-6),('M1/A',P_)
        assert A*a_>=(2.4 if ee>0 else 2.7) and B2<=.001 and B2*A/K<=.0057,('a*,B2',P_);tl=a>=a_;Ps=E(1.*tl);ls=B2*H*E((lam+m*G)*(a>=a2));assert ls<=11.1*B2*H*Ps*(1+1e-6)+1e-300,('loss',P_)
        if tl.any(): q=(b*z[tl]).min()*A/(K*H);low('b z A/(K H), a>=a*',q,P_);assert q>=.26,('gain',P_)
n=0
while n<num:
    s=1+10**g.uniform(-3,2.5);r=s*(1+10**g.uniform(-3,4));mode=g.integers(3)
    if mode==0: k=r*10**g.uniform(-3,2);b=s*10**g.uniform(-3,3)
    elif mode==1: k=r*10**g.uniform(-1.5,1.5);b=k*10**g.uniform(-3,0)      # small h against k
    else: b=r*10**g.uniform(-1,1);k=b*10**g.uniform(0,3)
    Q=min(r*(1-1e-9),r*g.choice([g.random(),10**g.uniform(-3,0),1-10**g.uniform(-4,0)]))
    if g.random()<.6: Q=min(Q,.99999*k*g.random()**.3)
    if g.random()<.25: k=r*10**(-2.5*g.random());Q=k+(r-k)*g.random()   # Q >= k
    elif g.random()<.6:                                    # aimed at complex pairs: choose H,K,P,w,s, then b,k,r and Q from nu^2 = b(k-Q)ub
        H=10**g.uniform(-1,2);K=H*25*10**g.uniform(0,g.choice([.3,2.5]));P=H*10**g.uniform(-1.5,1.4);w=P+K+2*(P*K)**.5*g.uniform(-1,1);s=(w+H)*g.random()**.5;b,k,r=P+H,K+H,w+H   # Q>0, r>s force P <~ 12H
        Q=k-(P*K-s*H)*(r+s-H)/(b*s)
        if not(0<Q<min(k,r) and r>s>1): cnt['aimed set rejected']+=1;continue
        cnt['aimed sets']+=1
    for al in(1,0): run(r,s,b,Q,k,al)
    n+=1
print(dict(cnt))
for q in ext: print('min %-32s %.4g at'%(q,ext[q][0]),ext[q][1])
print('largest error of the identities',dict(err))
assert cnt['Q<k, h*<=k/26']>0 and cnt['Q>=k, h*<=k/2']>0 and cnt['derivative block compared']>0 and cnt['  right side of (13.4) above rounding']>0 and cnt['  complex pair']>0 and cnt['Q>=k']>0,'a case was never sampled'
skp=sum(v for q,v in cnt.items() if q[:4] in('skip','no m','grid'));tst=cnt['Q>=k']+cnt['Q<k, 13.1-13.2 only'];print('trajectories tested',tst,'not tested',skp);assert tst>=.25*(tst+skp),'too many skipped'
print('ALL PASS')

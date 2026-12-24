# Checks proof.md section 12 (Theorem 8), written from the definitions: site equations and their parameter derivatives by matrix exponentials (no use of the
# auxiliary differential equations of the proof). Random r <= s, b, Q, k; the real exponent m is solved from m E_N[h] = k (all that section 12 uses). Asserts; refuses -O.
import sys,numpy as np
from scipy.linalg import expm
from scipy.integrate import cumulative_simpson
from collections import Counter
if not __debug__: sys.exit('run without -O')
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);num=int(sys.argv[2]) if len(sys.argv)>2 else 300
cnt=Counter();ext={}
def low(nm,val,P):                                        # record a minimum
    assert np.isfinite(val),(nm,'not finite',P)
    if nm not in ext or val<ext[nm][0]: ext[nm]=(float(val),P)
def traj(r,s,b,Q,k,al):
    R=r-Q;th=al*R/r;sc=r+s+b+k
    V=np.array([[-r,s,s,0],[R,-(s+k),0,0],[Q,k,-(s+b),0],[1,0,0,-(s+k)]],float)
    W=np.array([[0,0,0,0],[-th*Q,-k,0,0],[th*Q,k,0,0],[0,0,0,-k]],float)
    la=np.linspace(np.log(1e-5/sc),np.log(45.),1201);a=np.exp(la);kp=r+s+b+k
    M=np.block([[V,np.zeros((4,4))],[W,V]])
    Z=expm(a[:,None,None]*M[None])[:,:,0];return a,la,Z[:,:4],Z[:,4:]
def run(r,s,b,Q,k,al):
    a,la,x,xd=traj(r,s,b,Q,k,al);P=tuple(float('%.6g'%q) for q in(r,s,b,Q,k,al));p=x[:,:3].sum(1);pd=xd[:,:3].sum(1);good=p>1e-9
    if not good.all(): cnt['  trajectory cut where p <= 1e-9 (points %s)'%('below 1/2 of the grid' if good.mean()>.5 else 'more than 1/2 of the grid')]+=1
    a,la,x,xd,p,pd=(q[good] for q in(a,la,x,xd,p,pd));u0=x[:,0]/p;v=x[:,2]/p;h=b*v;u0d=xd[:,0]/p-u0*pd/p;vd=xd[:,2]/p-v*pd/p;z=v-vd;G=-pd/p;lam=-xd[:,3]/x[:,3]
    d=s+b;D=r+s;c=s+k;dl=1-al*(r-Q)/r;tol=1e-7
    V3=np.array([[-r,s,s],[r-Q,-(s+k),0],[Q,k,-(s+b)]])
    ev=np.linalg.eigvals(V3);H=-ev.real.max();
    if H<1e-5*(r+s+b+k): return cnt.update(['skipped: h_inf below eigenvalue accuracy'])
    assert u0d.min()>-tol and (vd/v).min()>-1e-6,('signs',P)
    assert (h<=max(Q,k)*(1+1e-9)).all() and (h<=(ii:=Q*u0+k*x[:,1]/p)*(1+1e-7)).all() and (ii<=r*u0*(1+1e-7)).all(),('h <= i <= r u0',P)
    low('z/(del v)',(z/v).min()/dl,P);assert (z/v).min()>-1e-6,('z',P)
    ea=x[:,3]/a;assert (np.diff(ea)<=1e-9*ea[:-1]).all(),('eta/a',P)
    if Q>=k:                                               # 12.3 uses only the trajectory, no m
        cnt['12.3 trajectories']+=1;hs=max(h.max(),H);j=hs-k;Phi=Q*Q+j*(h-k)-j*(r-k)*v-(Q-k)*u0*(h+j);low('Phi/k^2',Phi.min()/k**2,P);assert Phi.min()>0,('Phi',P)
        if j>0: cnt['12.3 with sup h>k']+=1;assert b>=r*k/Q*(1-1e-9) and (v<=Q/r*(1-u0)*(1+1e-7)+1e-12).all(),('v',P)
    # exponent m from m E_N[h] = k
    w=np.gradient(la)*a*np.exp(-a)*x[:,3];lp=np.log(p)
    def hb(m): N=w*np.exp(m*lp);return (N*h).sum()/N.sum()
    lo,hi=1.,1e5
    if hb(lo)*lo>k or hb(hi)*hi<k: return cnt.update(['no m in [1,1e5]'])
    for _ in range(80):
        m=(lo*hi)**.5
        if m*hb(m)<k: lo=m
        else: hi=m
    N=w*np.exp(m*lp);N/=N.sum();E=lambda f:(N*f).sum();hbar=E(h)
    if E(1.*(a>40))>1e-9: return cnt.update(['tail too long'])
    if Q>=k:
        if m<2: return cnt.update(['Q>=k, m<2'])
        cnt['Q>=k']+=1;low('1-hbar/H (Q>=k)',1-hbar/H,P);assert hbar<=H*(1+1e-6),('hbar',P)
    else:
        cnt['Q<k']+=1;alp=d+k-H;mu=(alp+D)/2;ub=s/(D-H);om2=b*(k-Q)*ub-((alp-D)/2)**2;t=b*Q/H;ee=t-mu;A=mu-H;S=r+s+b+k
        assert H<r and A>=s*(1-1e-9) and b<=2*A*(1+1e-9) and d+k<=3*A*(1+1e-6),('sizes',P)
        if ee>0 and om2+ee*ee>1e-6*S*S: assert ee<min(k,r)/2*(1+1e-6),('ee',P)
        assert hbar<=H*(1+1e-9),('hbar',P);low('1-hbar/H (Q<k)',1-hbar/H,P)
        br=dl*Q*u0+(k-h)*v;low('source/(k v)',(br/(k*v)).min(),P);assert (br>=k*v/8*(1-1e-9)).all(),('source',P)
        assert (lam<=k*a+G+1e-6*(k*a+G)).all() and (G<=-lp*(1+1e-6)+1e-12).all(),('lam',P)
        if abs(om2)<=1e-9*S*S: cnt['  |om^2| below rounding, 12.4-12.6 not tested']+=1
        if om2<-1e-9*S*S and not(ee>0 and ee*ee>-om2*(1+1e-6)): cnt['Q<k, real pair, no crossing']+=1
        if om2>1e-9*S*S:
            cnt['Q<k, complex pair']+=1;om=om2**.5;M1=(om2+ee*ee)**.5;ph=np.arctan2(om,ee);a1=ph/om;a2=a1+np.pi/om;B2=M1*np.exp(-A*a2)/(np.e*A)
            low('A/om',A/om,P);assert A/om>=7**.5*(1-1e-6) and M1<=(.63 if ee>0 else 2.04)*A,('A/om',P)
            assert B2<6e-5 and B2*A/k<=8e-4,('B2',P);low('A a*',A*a1,P);assert A*a1>=(1.71 if ee>0 else 4.15),('a*',P)
            f=H*M1/om*np.exp(-mu*a)*np.sin(om*a-ph);assert np.abs(f-(b*x[:,2]-H*p)).max()<1e-6*H,('f formula',P)
            assert (-lp<=H*a*(1+1e-6)+1e-12).all(),('p',P);assert (h[a>=a2]>=H*(1-B2)*(1-1e-7)).all(),('dip',P)
            Ps=E(1.*(a>=a1));P2=E(1.*(a>=a2));tl=a>=a1
            if tl.any(): low('b z A/(k H) for a>=a*',(b*z[tl]).min()*A/(k*H),P);assert (b*z[tl]>=.026*k/A*H).all(),('gain',P)
            ls=B2*H*E((lam+m*G)*(a>=a2));assert ls<=11.1*B2*H*Ps*(1+1e-6)+1e-300,('loss',P);assert ls<b*E(z),('loss against gain',P)
        elif om2<-1e-9*S*S and ee>0 and ee*ee>-om2*(1+1e-6):cnt['Q<k, real pair, one crossing']+=1;assert 2*mu*ee<=mu*mu/2*(1+1e-9),P
    Lq=E(x[:,0]/x[:,3]);assert abs(Lq/(s+1+2*k)-1)<2e-3,('E[q]',P,Lq/(s+1+2*k))
    C=E((h-hbar)*(lam+m*G));T=b*E(z)+C;low('T/E[h-hdot]',T/(b*E(z)),P);assert T>0,('T',P)
    L0=-xd[:,0]/x[:,0];q0=x[:,0]/x[:,3];e2=((1+s+k)*E(lam)+m*E(h*lam)-E(k+L0*q0))/E(k+L0*q0+(1+s+k)*lam);low('-|error of B E[lam] = E[k+Lq]-m E[h lam]|',-abs(e2),P);assert abs(e2)<2e-3,('E[lam]',P,e2)
    if hbar<=H and Q>=k: assert C>=-1e-6*hbar*E(lam+m*G),('covariance',P)
def algebra():                                             # (12.2), any r, s
    s=1+10**g.uniform(-3,3);r=s*10**g.uniform(-3,3);k=r*g.random();H=k/2*g.choice([1,g.random()]);Q=g.choice([r,k+(r-k)*g.random()]);D=r+s;c=s+k;ub=s/(D-H);X=Q-k;K=k+X*ub
    b=(c-H)*H/(K-H);al=c+b-H;t=b*Q/H;ls=(t-al)*(al+D);rs=D*D+b*X*ub;low('(12.2) right/left-1',rs/max(ls,1e-300)-1,(r,s,k,H,Q));assert ls<=rs*(1+1e-9),(r,s,k,H,Q)
for _ in range(20000): algebra()
n=0
while n<num:
    s=1+10**g.uniform(-3,2.5);r=s*g.choice([1,g.random(),10**g.uniform(-3,0)]);b=s*10**g.uniform(-3,3);k=r*10**g.uniform(-3,1.5);Q=r*g.choice([g.random(),10**g.uniform(-3,0),1-10**g.uniform(-4,0)])
    if g.random()<.4: b=k*10**g.uniform(-.3,.3)            # more complex pairs
    if g.random()<.3: Q=min(.99999*r,k*g.random())
    for al in(1,0): run(r,s,b,Q,k,al)
    n+=1
print(dict(cnt))
for q in ext: print('min %-26s %.4g at'%(q,ext[q][0]),ext[q][1])
tst=cnt['Q>=k']+cnt['Q<k'];print('trajectories',2*num,'tested',tst,'skipped',2*num-tst)
for q in('Q>=k','12.3 with sup h>k','Q<k','Q<k, complex pair','Q<k, real pair, no crossing'): assert cnt[q]>0,('a case was never sampled',q)
assert tst+sum(v for q,v in cnt.items() if q[:5] in('skipp','no m ','tail ','Q>=k,'))==2*num and tst>=.4*2*num,'uncounted or too many skips'
print('ALL PASS')

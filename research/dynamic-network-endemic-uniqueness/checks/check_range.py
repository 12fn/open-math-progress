# Independent test of every numbered claim of proof.md section 9 (range s >= 10 r, gamma = 0). Works from the ODEs; asserts; refuses -O.
# A test at sampled points supports the hand proof, it does not replace it.
import sys,numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
if not __debug__: sys.exit('run without -O')
def run(r,s,b,Q,k,al,n=1500):
    R=r-Q;D=r+s;c=s+k;d=s+b;th=al*R/r
    def F(a,y):
        u0,v,e,H,u0d,vd,Hd,L,lam_e=y;u1=1-u0-v;h=b*v;i=Q*u0+k*u1        # e = eta/p ; lam_e = -etadot/p
        idot=th*Q*u0+Q*u0d+k*u1-k*(u0d+vd)
        return [s-(D-h)*u0,i-(d-h)*v,u0-(c-h)*e,h,-(D-h)*u0d+u0*b*vd,idot-(d-2*h)*vd,b*vd,s*u0d/u0**2,u0*L+k*e-(c-h)*lam_e]
    tt=np.r_[0,np.geomspace(1e-3/(D+b+k),45/s,n)]
    Z=solve_ivp(F,(0,tt[-1]),[1]+[0]*8,method='LSODA',rtol=1e-11,atol=1e-15,t_eval=tt);assert Z.success
    return tt,Z.y,(R,D,c,d,1-th)
def hinf(r,s,b,Q,k):
    # double-precision eigenvalues are too coarse when h_inf << s (error 1.8e-4 relative seen at seed 2): 40-digit eigenvalues instead
    import mpmath as mp
    mp.mp.dps=40;r,s,b,Q,k=map(mp.mpf,map(float,(r,s,b,Q,k)));R=r-Q;V=mp.matrix([[-r,s,s],[R,-(s+k),0],[Q,k,-(s+b)]])
    E=mp.eig(V,left=False,right=False);return float(-max(mp.re(e) for e in E))
def hp_signs(P):
    # signs of the increments of h on a log grid, from the eigen-decomposition with 40 digits (used where LSODA noise exceeds the test threshold)
    import mpmath as mp
    mp.mp.dps=40;r,s,b,Q,k=map(mp.mpf,map(float,P));V=mp.matrix([[-r,s,s],[r-Q,-(s+k),0],[Q,k,-(s+b)]])
    E,W=mp.eig(V);C=mp.inverse(W)*mp.matrix([1,0,0]);prev=mp.mpf(0);out=[]
    for q in range(1,800):
        a=mp.mpf(10)**(mp.mpf(-3)+mp.mpf(q)*mp.mpf('4.3')/800)/s;x=[sum(W[i,j]*mp.exp(E[j]*a)*C[j] for j in range(3)) for i in range(3)]
        y=mp.re(b*x[2]/sum(x));d=y-prev;prev=y
        if abs(d)>mp.mpf(10)**-30*y: out.append(1 if d>0 else -1)
    return np.array(out)
cum=lambda a,f:np.r_[0,np.cumsum((f[1:]+f[:-1])/2*np.diff(a))]
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);u=lambda a,c:10**g.uniform(a,c)
worst={};cnt={}
def le(name,x,y,scale,tol=1e-7):           # claim x <= y ; margin (y-x)/scale
    m=float(np.min((y-x)/scale));worst[name]=min(worst.get(name,9e9),m);cnt[name]=cnt.get(name,0)+1
    assert m>-tol,(name,m,P)
N0=int(sys.argv[2]) if len(sys.argv)>2 else 1500
for q in range(N0):
    r=1.;s=10. if g.random()<.5 else 10+u(-1,3);b=u(-3,4) if g.random()<.6 else s*u(-1,1);Q=g.random() if g.random()<.6 else u(-4,0);t=g.random()
    k=Q*g.random() if t<.35 else (Q*(1+u(-3,3)) if t<.8 else s*u(-1.5,1));P=(r,s,b,Q,k)
    hi=hinf(*P)
    for al in(1,0):
        a,(u0,v,e,H,u0d,vd,Hd,L,le_),(R,D,c,d,de)=run(*P,al);u1=1-u0-v;h=b*v;i=Q*u0+k*u1;j=slice(1,None);z=v-vd
        idot=(1-de)*Q*u0+Q*u0d+k*u1-k*(u0d+vd);zi=i-idot;hs=max(h.max(),hi);lam=le_[j]/e[j];qq=u0[j]/e[j];lp=k+qq*(L[j]-lam);x=c*a
        le('9.1 u0>=s/D',s/D,u0,1);le('9.1 i<=r u0',i,r*u0,r);le('9.1 (d-r)v<=i',(d-r)*v,i,r);le('9.1 h<=max(Q,k)',h,max(Q,k),max(Q,k))
        if Q>=k: le('9.1 i<=Q',i,Q,Q)
        else: le('9.1 i<=k/9+8Q/9',i,k/9+8*Q/9,k)
        le('9.2 vdot>=0',-vd,0,1,1e-10);le('9.2 u0dot>=0',-u0d,0,1,1e-10);le('9.2 z>=0',-z,0,v.max(),1e-8)
        if Q>=k: le('9.3 zi>=6/7 del i',6/7*de*i,zi,de*Q);le('9.3 z>=5/7 del v',5/7*de*v,z,de*v.max())
        elif Q>=k/2: le('9.3 z>=.8 del v',.8*de*v,z,de*v.max())
        big=k+(qq*(L[j]+lam))
        le('9.4 lam\'>=-k h/h_sup',-k*h[j]/hs-lp,0,big,1e-6);le("9.4 lam'<=k+1.21h_sup",lp,k+1.21*hs,big,1e-6)
        m=a>=2/c;le('9.4 h>=2.2(r/c)h_sup, ca>=2',2.2*r/c*hs,h[m],hs);le('9.1f e upper',e,1/(c-r),1/c);le('9.1f e lower',10/11*(1-np.exp(-x))/c,e,1/c)
        G=s+(b+k)/2
        if Q>=k:
            dh=np.diff(h);sg=np.sign(np.where(abs(dh)<1e-9*hs,0,dh));sg=sg[sg!=0];
            if (np.diff(sg)>0).any(): cnt['hp']=cnt.get('hp',0)+1;assert (np.diff(hp_signs(P))<=0).all(),('hp h rises then falls',P)
            le('9.7 int(h-hinf)+',cum(a,np.maximum(h-hi,0))[-1],1.54*r/s**2*hi,r/s**2*hi);le('9.7 h_sup<=1.1125hinf',h.max(),1.1125*hi,hi)
        else:
            f=lambda:None;al_=d+k-hi;mu=(al_+D)/2;d0=(al_-D)/2;w=r-hi;u0i=s/(D-hi);nu2=b*(k-Q)*u0i;w2=nu2-d0*d0;t_=b*Q/hi;ee=t_-mu;A=mu-hi;M2=w2+ee*ee
            le('9.8 (9.4) nu^2=bk-alp hinf',abs(nu2-(b*k-al_*hi)),0,b*k+al_*hi,1e-9)
            if w2>1e-9*mu*mu or (ee>0 and M2>1e-9*mu*mu and w2<0):
                if ee>0: y1=s*hi/w;le('9.8 ee<min(k,r)/2',ee,min(k,r)/2,min(k,r));le('9.8 y1<=w1',y1,w+nu2/y1,w+nu2/y1);le('9.8 M^2<=bk',M2,b*k,b*k);pass
                if w2>0:
                    le('9.8 A/om>=6.48',6.48*w2**.5,A,A);le('9.8 omega^2',w2,r*(b+k)/2-(b-k)**2/4,r*G)
                    at=(np.arctan2(w2**.5,ee))/w2**.5
                else: kp=(-w2)**.5;at=np.arctanh(kp/ee)/kp
                le('9.8 c>=.84Gs',.84*G,c,G);le('9.8 A a*>=7.9',7.9,A*at,1);le('9.8 A>=.9Gs',.9*G,A,G)
                om=1.01*M2**.5*np.exp(-A*at)/(np.e*(A-(max(-w2,0))**.5));m=a>=at-.37/A
                if at<a[-1]: le('9.8 |h-hinf|<=om hinf after a*',abs(h[a>=at]-hi),om*hi,hi,1e-8)
                else: assert om<1e-12,('a* past horizon but om not negligible',P,om);cnt['far']=cnt.get('far',0)+1
                le('9.8 W1<=.0132k/Gs',om,.0132*k/G,k/G);le('9.8 h increasing to a*',-np.diff(h[a<at]),0,hs,1e-7)
                
                if m.any(): le('9.8 z>=.18(k/Gs)v after a_e',.18*k/G*v[m],z[m],k/G*v.max())
                else: assert at>=a[-1],P
                le('9.8 h<(1-om)hinf before',h[a<at-.37/A],(1-om)*hi,hi,1e-8)
            elif np.diff(h).min()>-1e-9*hs: le('9.8 h increasing',-np.diff(h),0,hs,1e-9)
            else: assert (hp_signs(P)>0).all(),('hp h increasing',P);cnt['hp']=cnt.get('hp',0)+1
print('high-precision rechecks of the shape of h:',cnt.pop('hp',0))
print('a* beyond the horizon 45/s (overshoot bound < 1e-12, not testable in doubles):',cnt.pop('far',0))
for n_ in worst: print('%-34s %6d cases, worst relative margin %.3g'%(n_,cnt[n_],worst[n_]))
print('ALL PASS')

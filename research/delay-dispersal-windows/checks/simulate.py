# The full consumer-resource model of the source (R_i,C_i,B_i; pulses), started from low density (floating point, evidence).
# usage: python3 simulate.py     about 2 minutes
#  dR=al-be R-a R C, dC=-m C, dB=a R; then C<-S(C(1+th B)), B<-0
import sys
if not __debug__: sys.exit('refusing to run under -O')
if sys.argv[1:]: print('usage: python3 simulate.py',file=sys.stderr); sys.exit(64)
import numpy as np
def run(S,m,al,be,a,th,tau,C0,periods,R0f=1.0,stop=None):
    n=len(m); R=al/be*R0f; C=np.full(n,C0/n); N=max(200,int(np.ceil(tau*max(m.max(),be.max())*40))); h=tau/N; tot=[C.sum()]
    f=lambda R,C:(al-be*R-a*R*C,-m*C,a*R)
    for _ in range(periods):
        B=np.zeros(n)
        for _ in range(N):
            k1=f(R,C);k2=f(R+h/2*k1[0],C+h/2*k1[1]);k3=f(R+h/2*k2[0],C+h/2*k2[1]);k4=f(R+h*k3[0],C+h*k3[1])
            R=R+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]);C=C+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]);B=B+h/6*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
        C=S@(C*(1+th*B)); tot.append(C.sum()); assert np.isfinite(tot[-1]) and np.isfinite(R).all(),'nan or infinity'
    return np.array(tot)
S=lambda d:np.array([[1-d,d],[d,1-d]])
cases=[('ratio 10, c equal',S(.64707),np.array([10.,1.]),6.9216*np.ones(2)),('ratio 1000',S(.3),np.array([10.,.01]),np.array([50.,.1]))]
from numpy.linalg import eigvals
for name,s,m,c in cases:
    be=np.ones(2);a=.1*np.ones(2);th=.5;al=c*be/(th*a)      # c_i = th a_i al_i/be_i
    lam=lambda t:np.log(max(eigvals(s*(np.exp(-m*t)*(1+c*t))[None]).real))
    if name=='ratio 1000': ts=[.05,2.,50.,2000.]
    else:
        T=np.geomspace(.005,8,4000); r=np.array([lam(t) for t in T]); k=np.where(np.diff(np.sign(r))!=0)[0]; assert len(k)==3
        ts=[T[:k[0]][r[:k[0]].argmax()],T[k[0]:k[1]][r[k[0]:k[1]].argmin()],T[k[1]:k[2]][r[k[1]:k[2]].argmax()],2*T[k[2]]]
    print(name,'m',m,'c',c)
    sg=''
    for t in ts:
        np_=30 if t<10 else 8 if t<100 else 3; x=run(s,m,al,be,a,th,t,1e-12,np_); g=np.log(x[-1]/x[-2]); assert x.max()<1e-4; 
        assert abs(g-lam(t))<1e-4*max(1,abs(g)),(t,g,lam(t)); sg+='+' if g>0 else '-'
        msg=f'  tau={t:.4g} measured log growth per period {g:.6f}, log lambda {lam(t):.6f}'
        if t<100:
            P=int(min(3000,max(200,40/abs(g)))); y=run(s,m,al,be,a,th,t,1e-3,P,R0f=.8); msg+=f'; from total density 1e-3, after {P} periods: {y[-1]:.3e}'
            assert (y[-1]>1e-2)==(g>0)
        print(msg,flush=True)
    assert sg=='+-+-'
print('ALL OK')

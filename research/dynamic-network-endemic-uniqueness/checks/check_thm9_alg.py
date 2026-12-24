# (13.4) after the first maximum of h, tested on the shifted variables alone (H=1, K>=25, any P,w,s): closed-form bound of dl against the closed-form lower bound of the right side. Asserts; refuses -O.
import sys,numpy as np
if not __debug__: sys.exit('run without -O')
g=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1);worst=np.inf;cnt=0;cx=0
for rep in range(40):
    n=250000;K=25*10**(g.uniform(0,3,n)*g.integers(0,2,n));P=K*10**g.uniform(-4,4,n);w=np.where(g.random(n)<.5,P+K+2*np.sqrt(P*K)*g.uniform(-1,1,n),K*10**g.uniform(-4,4,n))
    y1=np.minimum(np.minimum(P,K)*np.where(g.random(n)<.5,10**g.uniform(-8,0,n),1-10**g.uniform(-6,0,n)),np.where(g.random(n)<.7,(1+1/w)*g.random(n)**.3,np.inf));s=y1*w;A=s+(P+K+w)/2;nu2=P*K-s;om2=nu2-(P+K-w)**2/4;M2=nu2*(P-y1)*(K-y1)/y1**2
    for sg in(1,-1):
        ok=(nu2>0)&(M2>om2)&(om2>0)|(sg>0)&(nu2>0)&(om2<0)&(M2>0);e2=np.where(ok,M2-om2,1);ee=sg*np.sqrt(np.maximum(e2,0))
        ok&=(2*ee<np.minimum(w,y1)*(1+1e-9))&(ee>-(A+1))          # 2ee < min(w,y1) is 9.8(c); ee > -mu
        i=np.where(ok)[0];o=om2[i];E=ee[i];AA=A[i];q=np.sqrt(np.abs(o));a=np.where(o>0,np.arctan2(q,E)/q,np.arctanh(np.minimum(q/np.maximum(E,1e-300),1-1e-15))/q);Ap=np.where(o>0,AA,AA-q)
        assert (E<=AA/10*(1+1e-9)).all();dl2=M2[i]*np.exp(-2*Ap*a)/(np.e*Ap)**2;rhs=.7*w[i]*(P[i]-y1[i])*K[i];rt=rhs/np.maximum(dl2,1e-300);cnt+=len(i);cx+=(o>0).sum()
        if len(i): worst=min(worst,rt.min());assert rt.min()>=1,(rt.min(),K[i][rt.argmin()],P[i][rt.argmin()],w[i][rt.argmin()],s[i][rt.argmin()])
assert cx>1e5;print('records',cnt,'complex',cx,'min right/left of (13.4) %.4g'%worst,'ALL PASS')

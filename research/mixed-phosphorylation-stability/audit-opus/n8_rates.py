"""Numerical: frequency of l1>0 on the Hopf surface at random rates near Table 1; and window widths for the best."""
import warnings; warnings.filterwarnings('ignore')
from n1_scan import *; from cyc import *
def rel(kr,x):
    L,om,_=l1(kr,x); A=jac(kr,x); w,V=np.linalg.eig(A); i=np.argmin(abs(w.real)+1e9*(w.imag<=0)); v=V[:,i]; return L*(x[4]/abs(v[3]))**2
def scan(spread,seed,n=300,m=12,concmax=None):
    rng=np.random.default_rng(seed); H=[];rs=0;hit=0
    for _ in range(n):
        kr=T1*10**rng.uniform(-spread,spread,10); s=surface(kr,m,rng,-1.5,2.5)
        if len(s)==0: continue
        if concmax: s=s[(s[:,5:]<concmax).all(1)]
        if len(s)==0: continue
        rs+=1; hit+=(s[:,0]>0).any()
        for r in s:
            x=steady(kr,*r[2:5]); 
            if r[0]>0: H.append((rel(kr,x),*r,*kr))
        N[0]+=len(s)
    return rs,hit,np.array(H)
for spread,cm in ((.3,None),(.3,100),(.5,None),(1,None),(1,100)):
    N=[0]; rs,hit,H=scan(spread,int(spread*10)+(cm or 0),1000 if cm else 500,12,cm); print('rates within 10^+-%g of Table 1, totals<%s: rate vectors with a Hopf point %d, with some l1>0 %d; hopf points %d, l1>0 %d'%(spread,cm,rs,hit,N[0],len(H)),flush=True)
    if len(H)==0: continue
    H=H[np.argsort(-H[:,0])]; H=H[H[:,2]>1e-6]
    for h in H[:3]:
        kr=h[9:]; q,k,f=h[3:6]
        print('  rel l1 %.3g'%h[0],'q,k,f',np.round([q,k,f],5),'tot',np.round(h[6:9],3),'rates',np.array2string(kr,precision=4))
        fam=Fam(lambda f:(kr,steady(kr,q,k,f))); st=[0,None]; sd=np.sign(crit(kr,steady(kr,q,k,f*1.0001))) # sd>0: unstable for larger f
        def cb(U,M):
            d=(U[-1]/f-1)*sd
            if d<st[0]: st[0]=d; Y=U[:6*M].reshape(M,6); st[1]=(Y[:,3].min(),Y[:,3].max())
            return d>0 and st[0]<0
        try: continuation(fam,f,steps=30,cb=cb,ds=.01,dsmax=.1); print('     fold at |df/f| = %.3g, x5 at fold'%-st[0],st[1],'x5*',steady(kr,q,k,f)[4],flush=True)
        except Exception as e: print('     continuation failed',e)

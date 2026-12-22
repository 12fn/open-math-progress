import sys,math,time,numpy as np
from scipy import stats
from scipy.optimize import brentq
sys.path.insert(0,'..'); sys.dont_write_bytecode=True
import sing
rng=np.random.default_rng(20261222)
def phys(c):
    c2,c3,c4=c.T; r=c2+c3+c4
    with np.errstate(all='ignore'):
        inner=(8*c4>-3*c3)&(c4>0)
        ok=(c3<0)&(c2>0)&(r<1)&(2*c2+3*c3+4*c4>0)
        return ok&(~inner|(32*c2*c4>9*c3*c3))
def mod(c):
    c2,c3,c4=c.T; r=c2+c3+c4
    return (r<1)&(2*c2+3*c3+4*c4>0)&(c2>0)&(r>0)&(c3<0)&(c4>0)&(32*c2*c4>9*c3*c3)
def unmod(c):
    c2,c3,c4=c.T; r=c2+c3+c4
    with np.errstate(all='ignore'):
        q=3*c3/(8*c4)
        g=~((q>-1)&(q<0))|(c2>9*c3*c3/(32*c4))
    return (r<1)&(2*c2+3*c3+4*c4>0)&(c2>0)&(r>0)&(c3<0)&(c4>-1)&g
W=np.array([[-4.5,13.5],[-3*(4+3*2**.5),4+3*2**.5],[-6,14]])
def rej(n):
    out=[];tot=0;k=0
    # restrict to c3<0 half (P subset); keep the paper's wide box otherwise
    lo=W[:,0].copy(); hi=W[:,1].copy(); hi[1]=0
    while k<n:
        c=lo+(hi-lo)*rng.random((4_000_000,3)); c=c[phys(c)]; tot+=4_000_000; out.append(c); k+=len(c)
    vol=k/tot*np.prod(hi-lo)
    return np.concatenate(out)[:n],vol,vol/math.sqrt(k)
N=600_000
t0=time.time(); R,v,ev=rej(N); print('rejection vol P %.4f +- %.4f'%(v,ev),'time',round(time.time()-t0,1),flush=True)
print('modified frac',mod(R).mean(),'+-',math.sqrt(.0518*.948/N),'unmod==phys',(unmod(R)).all())
z=W[:,0]+(W[:,1]-W[:,0])*rng.random((5_000_000,3)); print('unmod vs phys disagreements in wide box',(unmod(z)!=phys(z)).sum())
# author transform
U=rng.random((N,3)); t0=time.time(); S=np.empty((N,3)); bad=0
for i,(a,b,c) in enumerate(U):
    try:S[i]=sing.transform(a,b,c)
    except ArithmeticError: bad+=1; S[i]=np.nan
print('author transform us/draw',(time.time()-t0)/N*1e6,'refused',bad,flush=True)
assert phys(S).all()
print('author modified frac',mod(S).mean())
for j,n in enumerate(['c2','c3','c4']): print('KS',n,stats.ks_2samp(R[:,j],S[:,j]).pvalue)
sR=R.sum(1); print('KS r=sum',stats.ks_2samp(sR,S.sum(1)).pvalue,'r^3 uniform',stats.kstest(sR**3,'uniform').pvalue)
# joint moments up to total degree 4
import itertools
zs=[]
for d in range(1,5):
  for e in itertools.combinations_with_replacement(range(3),d):
    a=np.prod(R[:,e],axis=1); b=np.prod(S[:,e],axis=1)
    zz=(a.mean()-b.mean())/math.sqrt((a.var()+b.var())/N); zs.append(zz)
print('34 moments deg<=4: max|z|',max(map(abs,zs)),'first nine',np.round(zs[:9],2))
# random projections
ps=[stats.ks_2samp(R@d,S@d).pvalue for d in rng.normal(size=(30,3))/[3,6,3]]
print('30 random projections min p',min(ps))
# joint chi2: equal count kd partition built from R only first half
def kd(pts,depth):
    if depth==0: return None
    j=depth%3; m=np.median(pts[:,j]); L=pts[:,j]<=m
    return (j,m,kd(pts[L],depth-1),kd(pts[~L],depth-1))
def leaf(t,p,depth):
    out=np.zeros(len(p),int); 
    def go(t,idx,code,d):
        if t is None: out[idx]=code; return
        L=p[idx,t[0]]<=t[1]; go(t[2],idx[L],2*code,d); go(t[3],idx[~L],2*code+1,d)
    go(t,np.arange(len(p)),0,depth); return out
tree=kd(R[:N//2],9)
a=np.bincount(leaf(tree,R[N//2:],9),minlength=512); b=np.bincount(leaf(tree,S,9),minlength=512)
print('2-sample chi2 on 512 joint cells p',stats.chi2_contingency(np.array([a,b]))[1])
# inverse map of rejection sample -> cube, own code
s18=18**.5
J=lambda v:9*s18*(np.arctan(s18*(v-2/3))+s18*(v-2/3)/(1+18*(v-2/3)**2))
D=12+J(1.)-J(0.)
def inv(c):
    a,b,cc=c[:,0],-.75*c[:,1],2*c[:,2]; r=c.sum(1)
    e=cc<=b; m=np.where(e,a-2*b+cc,a-b*b/np.where(cc==0,1,cc)); p=r-m
    s=np.where(e,2*b/p,12+J(1.)-J(np.where(e,1.,b/np.where(cc==0,1,cc))))
    return np.c_[s/D,r**3,(p/r)**2],e
C,e=inv(R); print('pulled-back cube: KS u,w,h',[stats.kstest(C[:,j],'uniform').pvalue for j in range(3)],'endpoint frac',e.mean(),12/D)
h=np.histogramdd(C,bins=(8,8,8),range=[(0,1)]*3)[0]; print('chi2 cube 8^3',stats.chisquare(h.ravel()).pvalue)
# seam window
w=np.abs(C[:,0]-12/D)<.01; lft=(w&e).sum(); print('seam: in window',w.sum(),'expect',.02*N,'left',lft,'right',w.sum()-lft)
CC,_=inv(S); print('round trip max err',np.abs(CC-U).max(), 'interior(.001) err',np.abs(CC-U)[((U>.001)&(U<.999)).all(1)].max())


"""How big is the small-ceiling gap for single-jump coins?  And worst case from balance for named designs."""
from core import *
def b1(S,K,M): return [0.]+[M if k>=K else 0. for k in range(1,S+1)]
for M,n in ((.1,300),(.05,1000),(.025,2400)):
    best=max((lam(cov(b1(S,K,M),n,np.eye(2*S+1)[S])),K) for K in range(int(.5/M),int(1.7/M),max(1,int(.12/M))) for S in [min(n,K+int(10/M))])
    print('M',M,'n',n,'best lambda',best[0],'K',best[1],'1+M',1+M,flush=True)
S=100
for name,b in [('ABCD a=%g'%a,[0.]+[(k**a-1)/(k**a+1) for k in range(1,41)]) for a in (.25,1,2,3,5)]+[('Chen B=%d p=%g'%(B,p),[0.]+[2*p-1]*(B-1)+[1.]) for B,p in ((2,.75),(3,.6),(3,2/3),(4,.6),(5,.75))]:
    S=len(b)-1; o=[lam(cov(b,n,np.eye(2*S+1)[S])) for n in (2,3,4,5,6,8,10,20,100,400)]
    print(name,'1+R %.6f'%(1+R_of(b)),np.round(o,6))

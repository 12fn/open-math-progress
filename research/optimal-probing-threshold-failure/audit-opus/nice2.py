"""Scan round-number two-state examples: B=2, Ep=Es=1, one unit in every H1 slot, p=(0.4,0.9), E=2, H1.
T>=2 and tau=T, so the state is reached after a success at E=2 by forced or free waiting."""
import itertools, vi
out=[]
for a,h12,h21,d in itertools.product([.75,.8,.85,.9],[.2,.3,.4,.5,.6,.7],[.01,.05,.1,.2,.3],[.01,.02]):
    J,W=vi.solve([[1-d,d],[d,1-d]],[.4,.9],B=2,alpha=a,h12=h12,h21=h21,TM=45,iters=200,tol=1e-8)
    sk,se,wa,pr=W[1]
    for T in (2,3,4):
        g=[sk[0,T-1,i]-se[0,T-1,i] for i in (0,1)]; r=wa[0,T-1,T-1,0]-pr[0,T-1,T-1,0]
        out.append((min(g[0],-g[1]),r,g[0],-g[1],T,a,h12,h21,d))
out.sort(reverse=True)
for d in (.01,.02):
    for T in (2,3,4):
        print('d',d,'T',T); [print('  ',['%.4g'%x for x in o]) for o in [o for o in out if o[-1]==d and o[4]==T][:7]]

"""Test of one_inner_bond_exact.py from the definition, at random rates: the coefficient of eps^2 from a schedule that is constant on 128 pieces (matrix exponentials,
exits counted, two_bonds_check.py), against (1/2) Re g_k (iw-A)^{-1} Q_k pi from the exact polynomials. Without an argument: 2 and 3 sites. With the argument 4: 4 sites."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__=='__main__' and sys.argv[1:] not in ([],['4']): raise SystemExit('unknown argument')
import numpy as np
from one_inner_bond_exact import run
from two_bonds_check import chain,gain
rng=np.random.default_rng(3)
for L in ((4,) if sys.argv[1:] else (2,3)):
    U=chain(L)
    for k in range(1,L):
        C,ex,I=run(L,k);ev=lambda p,x:sum(float(int(c))*np.prod([y**int(e) for y,e in zip(x,m)]) for m,c in p.to_dict().items())
        for _ in range(4 if L<4 else 2):
            r=np.exp(rng.normal(0,.6,L+1));r[k]=1;w=float(np.exp(rng.normal(0,.7)));x=[r[i] for i in range(L+1) if i!=k]+[w*w]
            n=len(I['cs'])-1;pv=sum(ev(c,x)*(1j*w)**(n-s) for s,c in enumerate(I['cs']))
            exact=.5*ev(ex,x)*ev(I['Fg'],x)*ev(I['Fq'],x)/ev(I['d'],x)**2/abs(pv)**2
            v=np.eye(L+1)[k];D=[(lambda a,b:(a-b)/d**2)(*gain(U,r,v,w,d,128)) for d in (.2,.1)];num=(4*D[1]-D[0])/3
            print('%d sites, bond %d:'%(L,k),'exact %.8e definition %.8e'%(exact,num),flush=True);assert exact<0 and num<0 and abs(num/exact-1)<2e-3,'exact coefficient against the definition'
print('CHECK PASSED')

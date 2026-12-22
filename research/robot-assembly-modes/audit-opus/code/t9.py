from hc import *
for n in (9,):
    w=np.exp(2j*np.pi/n)
    C=[(1.3*w**i,1.3*w**-i) for i in range(n)]
    for s in (1,2):
        R=solve(n,cyc(n),C,[0.83+.21j]*n,[1.37-.4j]*n,seed=s); print('regular',n,'configs',R['distinct'],'expected',2**(n+1)-2*(n+1),'s values',nsep(R['sols'],C,[0.83+.21j]*n),flush=True)

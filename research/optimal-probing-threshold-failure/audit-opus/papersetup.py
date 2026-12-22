"""Three-state chain with every other parameter as in the paper's Section VI-C:
B=9, Ep=Es=1, h12=h21=0.3, Bernoulli(0.4) arrivals in H1. Numerical (float) unless certified elsewhere."""
import numpy as np, vi, sys
P=[[.8,.2,0],[.1,.1,.8],[0,.1,.9]]
def go(p,a,TM,n):
    J,W=vi.solve(P,p,B=9,alpha=a,h12=.3,h21=.3,arr=(.6,.4),TM=TM,iters=n,tol=1e-9)
    out=[]
    for h in (0,1):
        sk,se,wa,pr=W[h]
        for e in range(8):
            for T in range(1,15):
                g=min(sk[e,T-1,0]-se[e,T-1,0],se[e,T-1,1]-sk[e,T-1,1])
                r=max((wa[e,T-1,k-1,c]-pr[e,T-1,k-1,c],k,c) for k in range(1,T+1) for c in range(3) if k>1 or c<2)
                if g>1e-6 and r[0]>1e-6: out.append((round(min(g,r[0]),4),round(g,4),round(r[0],4),'E',e+2,'T',T,'H%d'%(2-h),'tau',r[1],'c',r[2]))
    out.sort(reverse=True); print('p',p,'alpha',a,'cap',TM,'reversals',len(out),out[:4],flush=True)
for p in ([.5,.6,1],[.4,.5,.9]):
    for a,TM,n in ((.5,30,80),(.8,40,150),(.9,60,300),(1.,50,900)): go(p,a,TM,n)

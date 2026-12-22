"""Float checks quoted in AUDIT.md / EXTENSION.md."""
import numpy as np, vi
base=[(1,2),(3,),(4,),(3,),(4,)]
P=[[.002+.99*t.count(j)/len(t) for j in range(5)] for t in base]; p=[1/2,1/4,1/3,1/100,99/100]
J,W=vi.solve(P,p)
print('Original example, dry E=3: post-probe reversal and probe advantage by (T,tau,Cprev)')
sk,se,wa,pr=W[0]
for T in range(1,7):
    a,b=sk[1,T-1,1]-se[1,T-1,1],se[1,T-1,2]-sk[1,T-1,2]
    print('  T',T,'low sends by %.4f, high skips by %.4f'%(a,b),' tau>=2 with probe strictly best:',
          [(k,c,round(wa[1,T-1,k-1,c]-pr[1,T-1,k-1,c],4)) for k in range(2,T+1) for c in range(5) if wa[1,T-1,k-1,c]-pr[1,T-1,k-1,c]>1e-6][:4])
mn=np.minimum(sk,se)[1,1]; print('  W*(3,2,C,H2) by p:',sorted((round(x,4),round(float(y),4)) for x,y in zip(p,mn)))
print('Hand-proved example: p=(2/5,1/2,9/10), alpha=1/2, B=3, E=3,T=2,tau=1,Cprev=low,H2')
P3=[[.8,.2,0],[.1,.1,.8],[0,.1,.9]]; p3=[.4,.5,.9]
for h21 in (0,.02): vi.show(P3,p3,h12=.5,h21=h21)
print('Two-state chain and Conjecture 3, second half: alpha=.6, dry, E=3,T=1')
J,W=vi.solve([[.05,.95],[.95,.05]],[.1,1.],alpha=.6,h12=.5,h21=.001); print('  W* (p=.1, p=1):',np.minimum(W[0][0],W[0][1])[1,0])
print('Conjecture 4 scan: is probe-optimality an upper set in T?')
def c4(name,P,p,cap,**kw):
    J,W=vi.solve(P,p,TM=60,iters=250,tol=1e-10,**kw); bad=[]
    for h in (0,1):
        g=W[h][2]-W[h][3]
        for e in range(g.shape[0]):
            for k in range(1,cap):
                for c in range(len(p)):
                    s=g[e,k-1:cap,k-1,c]
                    for t in range(len(s)-1):
                        if s[t]>1e-6 and s[t+1:].min()<-1e-6: bad.append((round(min(s[t],-s[t+1:].min()),5),'residual E idx',e,'tau',k,'c',c,'T',k+t,'H%d'%(2-h))); break
    print('  ',name,len(bad),sorted(bad,reverse=True)[:2])
c4('original',P,p,20,B=3)
for a in (.5,.8): c4('three-state paper params a=%g'%a,P3,p3,20,B=9,alpha=a,h12=.3,h21=.3,arr=(.6,.4))
c4('two-state',[[.99,.01],[.01,.99]],[.4,.9],20,B=2,alpha=.8,h12=.5,h21=.05)

"""Cool-off rule of EXTENSION.md with sigma=gamma*log n, all channel states sampled exactly at visits."""
import math,random
from collections import deque
def run(a,c,n,T,seed):
    r=random.Random(seed);d=(1-a)/a;sg=a*math.log(n);Q=deque((0.,int(r.random()<a)) for _ in range(n-1));x=0;t=0.;R=0.;N=0;idle=0.
    while t<T:
        if x: w=r.expovariate(d);R+=min(w,T-t);t+=w;x=0;continue
        L,y=Q[0]
        if t>=L+sg:
            Q.popleft();Q.append((t,0));N+=1;x=int(r.random()<a+(y-a)*math.exp(-(t-L)/a))
        else:
            nt=t+r.expovariate(1.);e=min(nt,L+sg); idle+=e-t;t=e
            if nt<=L+sg: x=1
    return (R-c*N)/T,idle/T
if __name__=="__main__":
    for a,s in ((.4,.1),(.4,.6),(.7,.3)):
        c=s*a*a;G=1-(1-a)*c/a/a
        for n in (3,10,30,100,1000):
            X=[run(a,c,n,100000,1000*n+k) for k in range(16)];m=sum(x[0] for x in X)/16;se=(sum((x[0]-m)**2 for x in X)/15/16)**.5
            loss=(1-a)/a/a*n/(n-1)*(c/n+(1-c/a/a)*a*math.log(n)/(n-1))
            print(a,s,n,"sim %.5f +- %.5f (2se)"%(m,2*se),"upper G %.5f"%G,"guaranteed %.5f"%(G-loss),"ok" if G-loss-3*se<=m<=G+3*se else "FAIL")

# two-term critical expansion R = K[1-(2/3c)/sqrt(NG) -(3-4/N)log G/(8G)+O(1/G)]
from math import *
def idle(N,A):
    w=1.;s=1.;t=0.
    for i in range(1,N+1):
        w*=(N-i+1)/A; s+=w; t+=i*w
        if w<1e-19*s: break
    return t/s
c=sqrt(pi/2);K=2/sqrt(pi)
for N in (1,2,5,30,1000,10**6,10**8):
    A=N;o=[]
    Gs=[10,100,1000,10000]+([100000] if N<=1000 else [])
    if N>1000: Gs=Gs[:-1] if N>10**6 else Gs
    y=0
    for G in range(1,Gs[-1]+1):
        d=idle(N,A)
        if G in Gs:
            w=1.;s=1.;m=N*G
            # J via expansion if m huge
            if m>10**9: J=c+2/(3*sqrt(m))+c/(12*m)
            else:
                for i in range(1,m+1):
                    w*=(m-i+1)/m;s+=w
                    if w<1e-18:break
                J=s/sqrt(m)
            R=sqrt(N)/d/(sqrt(G)*J)
            pr=1-2/(3*c)/sqrt(m)-(3-4/N)*log(G)/(8*G)
            o.append(round(G*(R/K-pr),4))
        A+=d
    print(N,'G*(R/K - two-term):',o)

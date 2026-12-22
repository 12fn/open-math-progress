"""Event simulation with every channel's true path generated in full (no belief formula used), n=2.
(i) call-gapping at tau*, (ii) zero-cost mesh rule of the package, (iii) a fixed gap at c=0."""
import math, random
from formulas_check import root, rho
class Ch:
    def __init__(s,a,x,rng): s.d=(1-a)/a; s.x=x; s.r=rng; s.next=rng.expovariate(s.d if x else 1)
    def adv(s,t):
        while s.next<=t: s.x^=1; s.next+=s.r.expovariate(s.d if s.x else 1)
        return s.x
def gap(a,c,tau,T,seed):
    r=random.Random(seed); ch=[Ch(a,0,r),Ch(a,0,r)]; u=0;t=0.;R=0.;N=0;last=0.
    while t<T:
        dl=last+tau
        if ch[u].x==0 and t>=dl: u^=1; ch[u].adv(t); N+=1; last=t; continue
        nt=ch[u].next
        if t<dl: nt=min(nt,dl)
        nt=min(nt,T); R+=ch[u].x*(nt-t); t=nt; ch[u].adv(t)
    return (R-c*N)/T,N/T
def mesh(a,T,seed):
    """returns loss per unit time against max(X1,X2) on the same paths (zero for a perfect rule)"""
    r=random.Random(seed); ch=[Ch(a,0,r),Ch(a,0,r)];u=0;L=0.
    for j in range(T):
        for i in range(j+1):
            t=j+i/(j+1);e=j+(i+1)/(j+1); ch[0].adv(t);ch[1].adv(t)
            if ch[u].x==0: u^=1
            while t<e:
                nt=min(ch[0].next,ch[1].next,e); L+=(ch[1-u].x and not ch[u].x)*(nt-t); t=nt; ch[0].adv(t);ch[1].adv(t)
    return L/T
if __name__=="__main__":
    print("gamma c/g^2 tau | sim mean +- 2se | formula")
    for a,s in ((.4,.05),(.4,.5),(.7,.3),(.7,.95),(.15,.2)):
        c=s*a*a;q=root(a,c);tau=-a*math.log(q)
        X=[gap(a,c,tau,40000,k)[0] for k in range(24)]; m=sum(X)/24; se=(sum((x-m)**2 for x in X)/23/24)**.5
        print(a,s,round(tau,4),"|",round(m,5),"+-",round(2*se,5),"|",round(rho(a,q),5),"z=%.2f"%((m-rho(a,q))/se))
    for a in (.4,.7):
        print("c=0, gamma",a,"bound",1-(1-a)**2,"gap .2:",round(sum(gap(a,0,.2,40000,k)[0] for k in range(8))/8,4),
              "mesh rule loss vs best channel, by horizon:",[(T,round(sum(mesh(a,T,k) for k in range(6))/6,5)) for T in (50,200,800)])

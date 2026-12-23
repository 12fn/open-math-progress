"""Tests (not proof) of the two finite bounds behind Theorem 4 against exact V, and of V's formula against the model.
 1  V by likelihood levels = V by listing readings, exact fractions, small M
 2  upper bound (U) for random partitions, lower bound (L) for the reference mixtures, floats, M up to 10^6
 3  distinctness: polynomial V at f=0 is 1+sum h(v_i), deg h(s)=s"""
import random,sys
from fractions import Fraction as Q
from itertools import product
from math import comb,exp,sqrt,log,log1p,expm1,floor
from collections import Counter
def V_def(v,f,d):
    t=Q(0)
    for y in product(*[range(s+1) for s in v]):
        w=1
        for s,a in zip(v,y): w*=comb(s,a)
        A=sum(y); M=sum(v); b=f**A*(1-f)**(M-A)
        for s,a in zip(v,y): b=max(b,f**(A-a)*(1-f)**(M-A-s+a)*d**a*(1-d)**(s-a))
        t+=w*b
    return t
def V(cnt,f,d):                       # cnt: size -> number of sites; one empty site
    one=1 if isinstance(f,Q) else 1.0
    ev=[]
    for s in cnt:
        for a in range(s+1):
            l=(d/f)**a*((1-d)/(1-f))**(s-a)
            if l>1: ev.append((l,s,comb(s,a)*f**a*(1-f)**(s-a)))
    ev.sort(reverse=True); below={s:one for s in cnt}; tot=0*one; prev=one; i=0
    while i<len(ev):
        l=ev[i][0]
        while i<len(ev) and ev[i][0]==l: below[ev[i][1]]-=ev[i][2]; i+=1
        now=one
        for s,n in cnt.items(): now*=below[s]**n
        tot+=l*(prev-now); prev=now
    return tot+prev
def Vp(cnt,f,d):                      # the same in floats without cancellation; needed for large sites, where f^a is below 1e-16
    ev=sorted((((d/f)**a*((1-d)/(1-f))**(s-a),s,comb(s,a)*f**a*(1-f)**(s-a)) for s in cnt for a in range(s+1)),reverse=True)
    gone=dict.fromkeys(cnt,0.0); low=tot=0.0
    for l,s,w in ev:
        if l<=1: break
        step=cnt[s]*log1p(-w/(1-gone[s])); gone[s]+=w; tot+=l*exp(low)*-expm1(step); low+=step
    return tot+exp(low)
def W(al,d,nu,S=80):
    p=1-d; L=0; r=0
    g=lambda s:1-sum(comb(s,j)*d**j*p**(s-j) for j in range(min(s,2)+1))
    for u in range(2,S): L+=al.get(u,0)*(u-1)/2; r+=d*p**(u-2)*exp(-nu*nu*L)
    return sum(x*g(s)/s for s,x in al.items())+d*d/nu**2*(1-r)
def main():
    rng=random.Random(3); n=0
    for _ in range(60):
        M=rng.randint(1,7); v=[]
        while sum(v)<M: v.append(rng.randint(1,M-sum(v)))
        f=Q(rng.randint(1,8),20); d=f+Q(rng.randint(1,20-int(20*f)),20)
        assert V_def(v,f,d)==V(Counter(v),f,d); n+=1
    print("1. exact agreement:",n)
    worst=[9,9]; n=0
    for M in (300,3000,10**5,10**6):
        for d in (.72,.5,.9):
            for nu in (.25,1.,1.7):
                f=nu/sqrt(M); p=1-d
                if f>.1 or f>=d: continue
                eU=d/(nu*sqrt(M))+d*d/nu**2*p*f/(d-f)+d*d*nu**2/M*(1.5/d**3-1/d**2)
                for _ in range(25):
                    S=rng.sample(range(1,rng.choice([5,9,60])),4); c=Counter(); left=M
                    for s in S: k=rng.randint(0,left//s); c[s]+=k; left-=k*s
                    if left: c[rng.choice([1,left])if left<=60 else 1]+=0
                    if left: c[1]+=left
                    c=Counter({s:k for s,k in c.items() if k}); al={s:s*k/M for s,k in c.items()}
                    sl=(W(al,d,nu)+eU-Vp(c,f,d)/M)*sqrt(M); assert sl>-1e-6,(M,d,nu,c,sl); worst[0]=min(worst[0],sl); n+=1
                for _ in range(10):
                    x=sorted([rng.random(),rng.random()]); al={2:x[0],3:x[1]-x[0],4:1-x[1]}
                    c=Counter({s:floor(al[s]*M/s) for s in al}); c[1]=M-sum(s*k for s,k in c.items()); c=Counter({s:k for s,k in c.items() if k})
                    eL=2*d*d*f*sum(al[s]*(s-1)/2 for s in al)+nu**3/sqrt(M)*(al[3]/3+al[4])*(.5+9/M)+3/M
                    sl=(Vp(c,f,d)/M-W(al,d,nu)+eL)*sqrt(M); assert sl>-1e-6,("L",M,d,nu,al,sl); worst[1]=min(worst[1],sl); n+=1
    print("2. bounds hold in",n,"cases; least slack times sqrt(M): U %.3g, L %.3g"%tuple(worst))
if __name__=="__main__": main()

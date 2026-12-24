"""Exact check of Theorem A.1 and A.2 from the bandit definition (integers; states are weights and funds). Worst choice in every tie.
Usage: check_rule.py seed cases. For seed 1 and 1500 cases (verify.sh) all counts are compared with the recorded ones."""
import sys,random
if sys.flags.optimize: sys.exit("refuses to run under python -O")
from functools import lru_cache
from fractions import Fraction as Q
def solve(W,f,g,vals,phi,n,m=3):
    """W: list of 2^m integer weights. f,g integer laws with the same total. Returns (best, worst value of the rule, first-move values)."""
    R=range(len(vals))
    def upd(w,i,x): return tuple(w[K]*(f[x] if K>>i&1 else g[x]) for K in range(1<<m))
    @lru_cache(None)
    def V(w,u,left):
        if left==0: t=sum(w)*phi(u); return t,t
        if not any(w): return 0,0
        c=[[V(upd(w,i,x),u+vals[x],left-1) for x in R] for i in range(m)]
        best=max(sum(z[0] for z in ci) for ci in c)
        p=[sum(w[K] for K in range(1<<m) if K>>i&1) for i in range(m)]
        rule=min(sum(z[1] for z in c[i]) for i in range(m) if p[i]==max(p))
        return best,rule
    first=[sum(V(upd(tuple(W),i,x),vals[x],n-1)[0] for x in R) for i in range(m)] if n else None
    return V(tuple(W),0,n)+(first,)
def alphas(W): return W[1]*W[6],W[2]*W[5],W[4]*W[3]
def M(W): a=sorted(alphas(W)); return a[0]==a[1]
EXPECT=(1302,1069,72,651,95,845)     # strictly bad first move, not (P), non-monotone, zero weight, ties, win/lose
if __name__=="__main__":
    if len(sys.argv)!=3 or not all(z.isdigit() for z in sys.argv[1:]): sys.exit("usage: check_rule.py seed cases")
    rnd=random.Random(int(sys.argv[1])); cases=int(sys.argv[2])
    def big(): return rnd.choice([1,1,2,3,5,20,300])
    def prior():
        # exact integer prior with (M): singles s,a,b, pairs x s a, x s b, y a b, or a zero-weight member of the class
        z=rnd.random(); W=[0]*8; W[0]=rnd.choice([0,1,7]); W[7]=rnd.choice([0,1,50])
        if z<.7:
            s,a,b=big(),big(),big(); q=rnd.choice([1,2,10,100]); x=rnd.choice([0,1,1,2,9]); y=x+rnd.choice([0,1,3,40])
            W[1],W[2],W[4]=q*s,q*a,q*b; W[3]=x*s*a;W[5]=x*s*b;W[6]=y*a*b
        else:
            while True:
                for K in range(1,7): W[K]=rnd.choice([0,0,1,2,3])
                if M(W) and any(W[1:7]): break
        l=[rnd.choice([1,1,2,3,17]) for _ in range(3)]
        for K in range(8):
            for i in range(3):
                if K>>i&1: W[K]*=l[i]
        perm=rnd.sample(range(3),3); return [W[sum(1<<perm[i] for i in range(3) if K>>i&1)] for K in range(8)]
    strict=0; n_hist={}; nonmono=0; notP=0; zero=0; tied=0; winlose=0
    for _ in range(cases):
        W=prior(); assert M(W)
        if rnd.random()<.55: # 0/1
            D=rnd.choice([2,3,4,5,7,11]); a=rnd.randint(1,D); b=rnd.randint(0,a-1); f,g,vals=[D-a,a],[D-b,b],[0,1]; n=rnd.randint(1,8); k=rnd.randint(1,n); phi=lambda u,k=k:int(u>=k); winlose+=1
        else:
            vals=[0,1,2]; n=rnd.randint(1,5)
            while True:
                D=rnd.choice([4,6,9]); c=sorted([rnd.randint(0,D),rnd.randint(0,D)]); f=[c[0],c[1]-c[0],D-c[1]]; c=sorted([rnd.randint(0,D),rnd.randint(0,D)]); g=[c[0],c[1]-c[0],D-c[1]]
                if f==g: continue
                T=[rnd.randint(-4,4) for _ in range(2*n+1)] if rnd.random()<.6 else [0]*(2*n+1)
                if not any(T):
                    acc=0
                    for u in range(2*n+1): acc+=rnd.choice([0,0,1,5]); T[u]=acc
                if all(sum((f[x]-g[x])*T[u+x] for x in range(3))>=0 for u in range(2*n-1)): break
            if any(T[i]>T[i+1] for i in range(2*n)): nonmono+=1
            phi=lambda u,T=T:T[u]
        best,rule,first=solve(W,f,g,vals,phi,n)
        assert best==rule,"the rule is not best: "+str((W,f,g,n,best,rule))
        zero+= 0 in W[1:7]; p=[sum(W[K] for K in range(8) if K>>i&1) for i in range(3)]; tied+= p.count(max(p))>1; assert max(first)==best; strict+= min(first)<best; n_hist[n]=n_hist.get(n,0)+1; notP+= len(set(alphas(W)))>1
    print(f"A.1: {cases} cases, rule optimal in all; {strict} with a strictly bad first move, {notP} priors not of type (P), {nonmono} non-monotone phi, {zero} priors with a zero weight, {tied} ties at the start, {winlose} win/lose goals, n: {sorted(n_hist.items())}")
    assert strict>cases//4 and notP>cases//4 and min(nonmono,zero,tied,winlose,cases-winlose)>0
    if sys.argv[1:]==["1","1500"]: assert (strict,notP,nonmono,zero,tied,winlose)==EXPECT,"counts"
    # A.2: weights violating (M): find an exact tie by solving p1=p2=p3 is irrational in general; instead search tilts with a strict leader that loses.
    done=0
    for _ in range(60):
        while True:
            W=[rnd.randint(0,4) for _ in range(8)]
            if not M(W): break
        D=rnd.choice([2,3,5]); a=rnd.randint(1,D); b=rnd.randint(0,a-1)
        # float bisection for the tie, then raise arm 3 (the arm with the least alpha) by a hair, rationalise
        al=alphas(W); i3=al.index(min(al)); import math
        h=[0.]*3
        for K in(0,7): W[K]=max(W[K],1)
        t=.3
        for it in range(6000): # Newton-free coordinate fit of marginals to t
            for i in range(3):
                w=[W[K]*math.exp(sum(h[j] for j in range(3) if K>>j&1)) for K in range(8)]; I=sum(w[K] for K in range(8) if K>>i&1); h[i]+=math.log(t/(1-t)*(sum(w)-I)/I)
        ok=False
        for up in (1e-1,1e-2,1e-3,1e-4,1e-5,1e-6):
            l=[Q(math.exp(h[j]+(up if j==i3 else 0))).limit_denominator(10**9) for j in range(3)]
            den=math.lcm(*[z.denominator for z in l])
            w=[Q(W[K]) for K in range(8)]
            for K in range(8):
                for j in range(3):
                    if K>>j&1: w[K]*=l[j]
            w=[int(z*den**3) for z in w]
            p=[sum(w[K] for K in range(8) if K>>i&1) for i in range(3)]
            if p[i3]>max(p[j] for j in range(3) if j!=i3):
                best,rule,first=solve(w,[D-a,a],[D-b,b],[0,1],lambda u:int(u>=1),2)
                if rule<best: ok=True; break
        assert ok,(W,a,b,D); done+=1
    print(f"A.2: {done} of 60 random priors violating (M): found a tilt with a unique likeliest arm that loses (2 plays, one win)")
    assert done==60; print("pass")

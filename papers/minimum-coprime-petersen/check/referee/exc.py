import json,random,time
from math import gcd
def adj(n,s):
    A=[set() for _ in range(2*n)]
    for i in range(n):
        for a,b in ((i,(i+1)%n),(n+i,n+(i+s)%n),(i,n+i)): A[a].add(b);A[b].add(a)
    return A
def ok(n,s,L): return len(set(L))==2*n and min(L)>0 and all(gcd(L[x],L[y])==1 for x in range(2*n) for y in adj(n,s)[x])
# 17: from the stride-5 closed certificate by i -> 5i or so and exchanging rings
d=json.load(open('../stride5.json')); l=d['closed'][17-11]; v,u=l[0::2],l[1::2]
# GP(17,5): want GP(17,7): 5*7=35=1 mod 17. put V'_i=u_{5i}, U'_i=v_{5i}
L=[u[5*i%17] for i in range(17)]+[v[5*i%17] for i in range(17)]
print('GP(17,7) valid',ok(17,7,L),'max',max(L),L)
# 15: search GP(15,7) directly with max 35, evens on random max independent sets, simulated annealing on labels
def search(n,s,N,seed,tlim=200):
    A=adj(n,s); rnd=random.Random(seed); t0=time.time(); need=2*n-(N+1)//2
    while time.time()-t0<tlim:
        # random independent set of size need
        while True:
            S=set(); c=list(range(2*n)); rnd.shuffle(c); c.sort(key=lambda x:rnd.random())
            for x in c:
                if not A[x]&S: S.add(x)
            if len(S)>=need: break
            # local improvement
            for _ in range(300):
                x=rnd.randrange(2*n)
                if x in S: continue
                k=A[x]&S
                if len(k)<=1: S-=k; S.add(x)
                for y in range(2*n):
                    if y not in S and not A[y]&S: S.add(y)
                if len(S)>=need: break
            if len(S)>=need: break
        S=set(sorted(S)[:need]) if len(S)>need else S
        odd=[x for x in range(2*n) if x not in S]; ev=sorted(S)
        lab=[0]*(2*n); o=list(range(1,N+1,2)); rnd.shuffle(o)
        e=list(range(2,N+1,2)); rnd.shuffle(e)
        for x,q in zip(odd,o): lab[x]=q
        for x,q in zip(ev,e): lab[x]=q
        spare=e[len(ev):]
        cost=lambda x:sum(gcd(lab[x],lab[y])>1 for y in A[x])
        tot=sum(cost(x) for x in range(2*n))//2
        for it in range(30000):
            T=0.6*(1-it/30000)+.05
            import math
            if spare and rnd.random()<.3:
                x=rnd.choice(ev); k=rnd.randrange(len(spare)); b=cost(x); lab[x],spare[k]=spare[k],lab[x]; dlt=cost(x)-b
                if dlt>0 and rnd.random()>math.exp(-dlt/T): lab[x],spare[k]=spare[k],lab[x]
                else: tot+=dlt
            else:
                x,y=rnd.sample(ev if rnd.random()<.4 else odd,2); adjc=lambda:(gcd(lab[x],lab[y])>1) if y in A[x] else 0
                b=cost(x)+cost(y)-adjc(); lab[x],lab[y]=lab[y],lab[x]; dlt=cost(x)+cost(y)-adjc()-b
                if dlt>0 and rnd.random()>math.exp(-dlt/T): lab[x],lab[y]=lab[y],lab[x]
                else: tot+=dlt
            if tot==0: return lab
    return None
for seed in range(3):
    L=search(15,7,35,seed)
    print('GP(15,7) max35:',L and ok(15,7,L),L and max(L),L)
    if L: break

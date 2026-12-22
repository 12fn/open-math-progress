"""Referee: exact ceilings and thresholds for m=7 (Dilworth width) and finite checks of the shadow lemma."""
from itertools import permutations,combinations,product
from math import comb
import random
def width(els):
    els=list(els); adj=[[j for j,b in enumerate(els) if a!=b and a&b==a] for a in els]; mt=[-1]*len(els)
    def aug(u,seen):
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                if mt[v]<0 or aug(mt[v],seen): mt[v]=u; return True
        return False
    return len(els)-sum(aug(u,set()) for u in range(len(els)))
def allowed(m,p):
    P=(1<<p)-1;N=((1<<m)-1)^P
    return [e for e in range(1<<m) if e&P!=P and e&N!=N]
for m in (3,5,7):
    n=m//2
    for p in range(1,n+1):
        E=allowed(m,p); w=width(E); note=""
        if p==n:
            off=[e for e in E if bin(e).count('1')!=n]
            # does any antichain of the ceiling size use an error of another size?
            bad=[e for e in off if 1+width([f for f in E if f&e not in(e,f)])>=w]
            note=f" ceiling antichain unique (middle level minus P): {not bad}"
        print(f"m={m} p={p} width of allowed errors={w} claimed bound={comb(m,n)-comb(m-p,n-p)} ceiling={comb(m,n)-1}{note}",flush=True)
def caps(m,p,size):
    best={}
    seen=set()
    for o in permutations(range(m)):
        w=tuple(x<p for x in o); t={}
        S=0
        for k in range(1,m):
            S|=1<<o[k-1]
            if w[k-1]!=w[k]:
                for e in (S^((1<<p)-1), S^((1<<m)-1)^((1<<p)-1)):
                    if bin(e).count('1')==size: t.setdefault(bin(e&((1<<p)-1)).count('1'),set()).add(e)
        for i,s in t.items(): best[i]=max(best.get(i,0),len(s))
        for i in range(n_:=size+1):
            j=m-2-2*i-0
        key=sum(len(s) for i,s in t.items() if i in MID)
        best['mid']=max(best.get('mid',0),key)
    return best
for m,p,size,MID,layer in ((5,2,2,(0,1),None),(7,3,3,(1,),comb(3,1)*comb(4,2)),(6,3,2,(1,),9),(8,4,3,(1,2),48)):
    c=caps(m,p,size); tot=layer or 0
    if m==5: tot=max(comb(2,i)*comb(3,2-i) for i in(0,1)); c['mid']=2
    print(f"m={m}: most errors of the widest layer(s) {MID} one feature can give = {c['mid']}, layer total={tot}, so at least {-(-tot//c['mid'])} features",flush=True)
# shadow lemma, exhaustive n=2,3; random/greedy n=4,5
def shadow(K,n2): return {s^(1<<i) for s in K for i in range(n2) if s>>i&1}
for n in (2,3):
    X=(1<<2*n)-1; pr=[(s,X^s) for s in range(X+1) if bin(s).count('1')==n and s&1]
    eq=set();ok=True
    for ch in product((0,1,2),repeat=len(pr)):
        K=[p[c-1] for p,c in zip(pr,ch) if c]
        d=len(shadow(K,2*n))-len(K); ok&=d>=0
        if d==0 and K: eq.add(len(K))
    print(f"n={n}: |shadow|>=|K| for all {3**len(pr)} families: {ok}; sizes at equality {eq}; half the level={comb(2*n,n)//2}")
rng=random.Random(5)
for n in (4,5):
    X=(1<<2*n)-1; lv=[s for s in range(X+1) if bin(s).count('1')==n]; worst=99
    for t in range(300):
        K=set(); k=rng.randrange(1,len(lv)//2+1); c=rng.choice(lv)
        for s in sorted(lv,key=lambda s:(bin(s&c).count('1')*rng.random()**.3),reverse=True):
            if X^s not in K: K.add(s)
            if len(K)==k:break
        worst=min(worst,len(shadow(K,2*n))-len(K))
    star=[s for s in lv if not s&1]
    print(f"n={n}: 300 random families, least |shadow|-|K| = {worst}; all n-sets missing one point: {len(shadow(star,2*n))-len(star)}")

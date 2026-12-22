# Definition 1 from scratch: explicit rank distributions, exact rationals, random beliefs, several admissible preferences,
# vs interval test, on random states of small round robins.  Also an adaptive-schedule check (leaf distribution via random adaptive trees).
import random, itertools
from fractions import Fraction as F
from collections import defaultdict
def rel(sc,i,j): return (sc[i]>sc[j])-(sc[i]<sc[j])
def dom_vec(sc,c): return tuple(rel(sc,c,j) for j in range(len(sc)) if j!=c)
def prefs(n,rng):
    out=[lambda v: tuple([-sum(x<0 for x in v), -sum(x<=0 for x in v)])]   # Plex
    for _ in range(3):
        U=[sorted(rng.sample(range(-500,500),3)) for _ in range(n-1)]
        out.append(lambda v,U=U: sum(U[k][x+1] for k,x in enumerate(v)))
    return out
def dist(n,sc,rest,bel,c,pref,rng):
    # adaptive random tree
    d=defaultdict(F)
    def go(sc,rest,p):
        if not rest: d[pref(dom_vec(sc,c))]+=p; return
        e=rng.choice(rest); r=[x for x in rest if x!=e]; a,b=e
        for w,q in((a,bel[e]),(b,1-bel[e])):
            s=list(sc); s[w]+=1; go(s,r,p*q)
    go(sc,rest,F(1)); return d
def dominates(d2,d1):
    ks=sorted(set(d1)|set(d2)); A=B=F(0); strict=False
    for k in ks:
        A+=d1[k];B+=d2[k]
        if B>A: return False
        if B<A: strict=True
    return strict
def interval(sc,deg,c): return any(sc[c]<=sc[j]+deg[j] and sc[j]<=sc[c]+deg[c] for j in range(len(sc)) if j!=c)
rng=random.Random(7); cnt=[0,0]; third=0
for t in range(9000):
    n=rng.choice([5,6,7]); E=list(itertools.combinations(range(n),2)); rng.shuffle(E)
    m=rng.randint(1,min(6,len(E))); rest=E[:m]; sc=[0]*n
    bias=rng.random()
    for a,b in E[m:]: sc[a if rng.random()<bias else b]+=1
    deg=[sum(x in e for e in rest) for x in range(n)]
    if all(interval(sc,deg,c) for c in rest[0]) and rng.random()<.97: continue
    e=rest[0]; r=rest[1:]
    bel={x:F(rng.randint(1,99),100) for x in E}
    for c in e:
        T=interval(sc,deg,c); cnt[T]+=1
        for pf in prefs(n,rng):
            sw=list(sc);sw[c]+=1; o=e[0]+e[1]-c; sl=list(sc);sl[o]+=1
            dw=dist(n,sw,r,bel,c,pf,rng); dl=dist(n,sl,r,bel,c,pf,rng)
            got=dominates(dw,dl); assert not dominates(dl,dw)
            assert got==T,(sc,rest,c)
print("definition vs interval test agree; irrelevant/relevant participant cases:",cnt)

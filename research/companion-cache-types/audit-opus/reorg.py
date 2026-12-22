import random
from sim import M,mark
def opt(MM,seq,byp):
    n,ks=MM.n,MM.ks
    feas=lambda s:sum(max(0,sum(q[0]==i for q in s)-ks[i]) for i in range(MM.m))<=n
    cur={frozenset():0}
    for p in seq:
        nx={}
        def add(c,v):
            if nx.get(c,1e9)>v:nx[c]=v
        for c,v in cur.items():
            if p in c:add(c,v);continue
            if byp:add(c,v+1)
            if feas(c|{p}):add(c|{p},v+1)
            for q in c:
                d=(c-{q})|{p}
                if feas(d):add(d,v+1)
        lo=min(nx.values());cur={c:v for c,v in nx.items() if v<=lo+MM.K}
    return min(cur.values())
rng=random.Random(7);cnt=0
for it in range(4000):
    n,ks=rng.choice([(1,(1,1)),(1,(1,1,1)),(2,(1,1,1)),(1,(2,1)),(1,(2,1,1)),(1,(1,1,2,1)),(2,(1,1)),(2,(1,1,1,1))])
    MM=M(n,ks);pg=[(i,x) for i in range(len(ks)) for x in range(rng.randint(1,ks[i]+2))]
    seq=rng.choices(pg,[rng.random()**2 for _ in pg],k=rng.randint(5,60))
    for mode,b in(('sel',0),('bypass',1)):
        c,r=mark(MM,seq,mode);o=opt(MM,seq,b);assert r<=o and c<=(MM.S+b)*o+MM.K;cnt+=1
print("free-reorg offline ok",cnt)

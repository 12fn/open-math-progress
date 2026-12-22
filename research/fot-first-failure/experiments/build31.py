from itertools import combinations,product
from random import Random
R=Random(717)
def norm(a,b):
    if a>b:a,b=b,a
    return (a//3,b//3,(b-a)%3)
def pairs(row):
    return frozenset(norm(a,b) for a,b in combinations(row,2))
def trans(row,s):
    return [3*(x//3)+(x+s)%3 for x in row]
allpairs={(a,b,d) for a,b in combinations(range(8),2) for d in range(3)}
triples=[(a,b,c) for a,b,c in combinations(range(24),3) if a//3<b//3<c//3]
def complete(star):
    left=allpairs-set().union(*(pairs(row) for row in star))
    assert len(left)==48
    def masks(t,k):
        return pairs(t)|frozenset((k,x) for x in t)
    pool={x:[] for x in left|{(k,i) for i in range(24) for k in range(2)}}
    for t in triples:
        if pairs(t)<=left:
            for k in range(2):
                Q=masks(t,k)
                for x in Q:pool[x].append((Q,k,t))
    nodes=0
    def go(left,path):
        nonlocal nodes
        nodes+=1
        if nodes>2000:return None
        if not left:return path
        choices=None
        for x in left:
            M=[y for y in pool[x] if y[0]<=left]
            if not M:return None
            if choices==None or len(M)<len(choices):choices=M
            if len(M)==1:break
        for Q,k,t in choices:
            ret=go(left-Q,path+[(k,t)])
            if ret:return ret
    return go(frozenset(pool),[])
def search():
    for it in range(1000):
        star=[]
        used=set()
        for j in range(3):
            v=R.sample(range(8),8)
            for z in (v[:4],v[4:]):
                opts=[[3*x+y for x,y in zip(z,c)] for c in product(range(3),repeat=4)]
                avail=[p for p in opts if not pairs(p)&used]
                if not avail:break
                b=R.choice(avail)
                used|=pairs(b)
                star.append(b)
        if len(star)<6:continue
        sol=complete(star)
        if sol:
            print(star,sol,it,flush=True)
            return
if __name__=='__main__':search()

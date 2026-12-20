"""Generate small examples by adding leaves and minimizing by variable elimination."""
from itertools import product
import json
from pathlib import Path

def rot(x,y):
    return -y,x+y

def orbit(points):
    for _ in range(6):
        yield points
        yield [(y,x) for x,y in points]
        points=[rot(x,y) for x,y in points]

def canonical(points):
    def shift(p):
        u,v=min(p)
        return sorted((x-u,y-v) for x,y in p)
    return tuple(min(map(shift,orbit(points))))

directions=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

def grow(pool):
    result=set()
    for p in pool:
        border={}
        for a,b in p:
            for c,d in directions:
                w=a+c,b+d
                if w not in p:
                    border[w]=border.get(w,0)+1
        result.update(canonical(p+(w,)) for w in border if border[w]==1)
    return result

def graph(p):
    faces=[[(3*a+x+u,3*b+y+v) for (x,y),(u,v) in zip(directions,directions[1:]+directions[:1])] for a,b in p]
    ids={p:j for j,p in enumerate(sorted(set().union(*faces)))}
    g=[set() for _ in ids]
    for f in faces:
        for x,y in zip(f,f[1:]+f[:1]):
            g[ids[x]].add(ids[y])
            g[ids[y]].add(ids[x])
    return g

def minimize(g,ind):
    # Bucket elimination on closed-neighborhood constraints. Carry chosen-set masks.
    factors=[]
    for v,neighbors in enumerate(g):
        bit=1<<v
        scope=sum(1<<w for w in neighbors)+bit
        table={}
        subset=scope
        while subset:
            if not (ind and subset&bit and subset!=bit):
                table[subset]=(int(bool(subset&bit)),subset&bit)
            subset=(subset-1)&scope
        factors.append((scope,table))
    todo=set(1<<v for v in range(len(g)))
    while todo:
        def bag(bit):
            u=0
            for s,_ in factors:
                if bit&s:u|=s
            return u
        b=min(todo,key=lambda v:(bag(v).bit_count(),v))
        todo.remove(b)
        u=bag(b)
        here=[pair for pair in factors if pair[0]&b]
        factors=[pair for pair in factors if not pair[0]&b]
        table={}
        t=u
        while True:
            cost=mask=0
            for s,f in here:
                if t&s not in f:break
                c,m=f[t&s]
                cost+=c
                mask|=m
            else:
                key=t&~b
                table[key]=min(table.get(key,(999,0)),(cost,mask))
            if not t:break
            t=(t-1)&u
        factors.append((u&~b,table))
    assert len(factors)==1
    c,m=factors[0][1][0]
    return [v for v in range(len(g)) if m>>v&1]

if __name__=='__main__':
    pool={((0,0),)}
    out=[]
    for n in range(1,9):
        print(n,len(pool),flush=True)
        for p in sorted(pool):
            g=graph(p)
            a,b=(minimize(g,i) for i in (False,True))
            if len(a)<len(b):
                print('gap',p,len(a),len(b),flush=True)
            out.append([p,a,b])
        if n!=8:pool=grow(pool)
    with open(Path(__file__).resolve().parents[1]/'small.json','w') as f:
        f.write('[\n'+',\n'.join(json.dumps(x,separators=(',',':')) for x in out)+'\n]\n')

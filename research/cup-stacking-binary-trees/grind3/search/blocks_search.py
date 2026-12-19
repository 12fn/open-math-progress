"""Untrusted exploratory solver. Use heaps rooted at 1, tail = 0. """
import sys,pickle,random,itertools,json,functools
from verify import old as a
P=pickle.load(open('../blocks3.pkl','rb'))
def dist(x,y):
    if x*y==0:return max(x,y).bit_length()
    return a.dist(x,y)
def tops(verts):
    start=(1,)*len(verts)
    todo={start:[]}
    done=set()
    while todo:
        p,m=todo.popitem()
        done.add(p)
        q=[(i,b) for i,b in enumerate(p) if b]
        if len(q)<=4:
            yield [(b,verts[i]) for i,b in q],m
        for i,b in q:
            for j,g in q:
                if i!=j and dist(verts[i],verts[j])==b:
                    t=list(p);t[i]=0;t[j]+=b;t=tuple(t)
                    if t not in done:todo[t]=m+[(verts[i],verts[j])]
def options(R,v,m,top=None):
    # R dictionary of T3 block -> receiver height
    bs={}
    for r,j in R.items():
        if r!=v:
            w=dist(v,r)+6-j if v else 0
            bs.setdefault(w,[]).append(r)
    def generate():
        if v==0:
            yield from top
        else:
            for p,moves in P.items():
                if len(p)>(4 if v in R else 5): continue
                if not all(b+i in bs or i==R.get(v) for b,i in p):continue
                pos={x:1 for x in range(1,16)}
                a.play(pos,moves)
                yield [(b,a.shift(x,v)) for x,b in pos.items() if b],[(a.shift(x,v),a.shift(y,v)) for x,y in moves]
    found={}
    for p,mv in generate():
        poss=[]
        for b,x in p:
            if v:
                i=m-a.depth(x)
                w=2 if False else b+i
                poss.append(bs.get(w,[])+([v] if i==R.get(v) else []))
            else:
                poss.append([r for r,j in R.items() if dist(x,r)+3-j==b])
        for dest in itertools.product(*poss):
            if dest.count(v)!=(v in R): continue
            cv=tuple(sum(b for (b,x),t in zip(p,dest) if t==r) for r in R)
            found[cv]=(mv,[(x,t) for (b,x),t in zip(p,dest)])
    return list(found.items())
def solve(m,c,R,top,lim=100000):
    vlist=[0]+list(range(2**(m-3),2**(m-2)))
    opts={v:options(R,v,m,top) for v in vlist}
    vlist.sort(key=lambda v:len(opts[v]))
    if not opts[vlist[0]]:return
    cap=[m+c-j for j in R.values()]
    def go(i):
        nonlocal lim
        if i==len(vlist):return []
        if lim<=0:return
        lim-=1
        v=vlist[i]
        for cv,p in opts[v]:
            if all(b<=cap[t] for t,b in enumerate(cv)):
                for t,b in enumerate(cv):cap[t]-=b
                res=go(i+1)
                if res!=None:return [(v,p)]+res
                for t,b in enumerate(cv):cap[t]+=b
    res=go(0)
    if res:
        rec={v:x for v,(mv,xs) in res for x,t in xs if v==t}
        moves=[z for v,(mv,xs) in res for z in mv]+[(x,rec[t]) for v,(mv,xs) in res for x,t in xs if v!=t]
        return save(m,c,moves,rec.values())
def save(m,c,moves,rec,l=1):
    f=lambda v:a.shift(v,2**c) if v>0 else 2**(c-1+v)
    mv=[(f(x),f(y)) for x,y in moves]+[(f(x),1) for x in rec]
    a.check_z_moves(m,l,c,mv)
    print('YES',m,l,c,len(mv))
    data=dict(m=m,l=l,c=c,moves=mv)
    json.dump(data,open(f'z{m}_{l}_{c}.json','w'))
    return True
if __name__=='__main__':
    m,c=map(int,sys.argv[1:3]);top=list(tops(list(range(8))))
    print(len(top))
    for _ in range(50):
        n=2**(m+1)
        k=(n+m+c-1)//(m+c)
        js=[0]*k
        for i in range(k*(m+c)-n):
            j=random.choice([j for j in range(k) if js[j]<3])
            js[j]+=1
        R=dict(zip(random.sample(range(2**(m-3),2**(m-2)),k),js))
        print(R,flush=True)
        if solve(m,c,R,top):break

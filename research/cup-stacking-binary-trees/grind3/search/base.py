"""Search for a requested population inside a height seven tree or band.
The subtree root is 1. The tail starts at 0 and continues at -1, -2, ..."""
from blocks_search import *
cache=functools.lru_cache(None)
def vd(v):
    return a.depth(v) if v>0 else v-1
def dist(x,y):
    if min(x,y)<=0:return abs(vd(x)-vd(y))
    return a.dist(x,y)
@cache
def templates(j):
    out=[]
    for p,moves in P.items():
        if len(p)>5:continue
        for keep in (set((b,i) for b,i in p if i==j) if j>=0 else {None}):
            rest=list(p)
            if keep:rest.remove(keep)
            if any(not 5<=b+i<=14 for b,i in rest):continue
            pos={x:1 for x in range(1,16)}
            a.play(pos,moves)
            keepv=next((x for x,b in pos.items() if (b,3-a.depth(x))==keep),None)
            out.append((keepv,pos.get(keepv,0),[(x,b,b+3-a.depth(x)) for x,b in pos.items() if b and x!=keepv],moves))
    return out
@cache
def top(verts):
    # Search for outgoing packets. Keep a lower bound on all possible jump distances.
    low=[min([dist(x,v)+0 for v in range(16,32)]) for x in verts]
    D=[[dist(x,y) for y in verts] for x in verts]
    start=(1,)*len(verts)
    todo={start:[]}
    done=set()
    out=[]
    while todo:
        p,m=todo.popitem()
        done.add(p)
        q=[(i,b) for i,b in enumerate(p) if b]
        if all(b>=low[i] for i,b in q):
            out.append((None,0,[(verts[i],b,None) for i,b in q],m))
        for i,b in q:
            for j,g in q:
                if i!=j and D[i][j]==b:
                    t=list(p);t[i]=0;t[j]+=b;t=tuple(t)
                    if t not in done:todo[t]=m+[(verts[i],verts[j])]
    return out
@cache
def topopts(l):
    if l==-1:return []
    if l==-2:return [top((2,4,5,8,9,10,11)),top((3,6,7,12,13,14,15))]
    left=(2,4,5,8,9,10,11)
    right=(3,6,7,12,13,14,15)
    path=tuple(range(1-l,2))
    # longer paths can form an outward packet themselves
    if l>=5:
        paths=[]
        def solve(path,r):
            k=path.index(r)
            return endpath(path[:k][::-1])+([(path[0],r)] if k else [])+endpath(path[k+1:])+([(path[-1],r)] if k<len(path)-1 else [])
        def endpath(seq):
            return (endpath(seq[:-1][::-1])+[(seq[0],seq[-1])]) if len(seq)>1 else []
        for d in range(4,8):
            x=1+d-len(path)
            if x in path:paths.append((None,0,[(x,len(path),None)],solve(path,x)))
        return [top(left),top(right),paths]
    if l>=3:return [top(left),top(right),top(path)]
    return [top(left+path),top(right)]
def opts(R,v,templ):
    rr=list(R)
    weights=[(dist(v,r)+6-j if v else 0) for r,j in R.items()]
    buckets={w:[t for t,z in enumerate(weights) if w==z and rr[t]!=v] for w in set(weights)}
    found={}
    for kv,b,parts,moves in templ:
        if v:
            choices=[buckets.get(w,[]) for x,n,w in parts]
        else:
            choices=[[t for t,r in enumerate(rr) if dist(x,r)+3-R[r]==n] for x,n,w in parts]
        for dest in itertools.product(*choices):
            cv=[0]*len(R)
            if kv:cv[rr.index(v)]=b
            for (_,n,_),t in zip(parts,dest):cv[t]+=n
            found[tuple(cv)]=(kv,moves,[(x,rr[t]) for (x,n,w),t in zip(parts,dest)])
    return list(found.items())
def attempt(l,ls,lim):
    if len(ls)>16:return
    R={v:j for (n,j),v in zip(ls,random.sample(range(16,32),len(ls)))}
    opt=[opts(R,0,t) for t in topopts(l)]
    if not all(opt):return
    vlist=[0]*len(opt)+list(range(16,32))
    opt+=[opts(R,v,templates(R.get(v,-1))) for v in range(16,32)]
    if not all(opt):return
    rem=[b for b,j in ls]
    S=sat(opt,rem,lim)
    if S:
        mv=[];rec={};cross=[]
        for v,os,i in zip(vlist,opt,S):
            kv,ms,xs=os[i.bit_length()-1][1]
            f=lambda x:a.shift(x,v) if v else x
            if kv:rec[v]=f(kv)
            mv.extend((f(x),f(y)) for x,y in ms)
            cross.extend((f(x),t) for x,t in xs)
        return mv+[(x,rec[t]) for x,t in cross]
def sat(opts,rem,lim):
    # masks per (receiver, block, amount)
    groups=[]
    for i in range(len(rem)):
        col={}
        for b,oo in enumerate(opts):
            d={}
            for n,(cv,p) in enumerate(oo):
                d[cv[i]]=d.get(cv[i],0)|(1<<n)
            if len(d)>1 or 0 not in d:col[b]=list(d.items())
        groups.append(col)
    def go(S):
        nonlocal lim
        lim-=1
        if lim<0:return
        dirty=set(range(len(rem)))
        while dirty:
            i=dirty.pop()
            targets=[(b,[(k,mask) for k,mask in row if S[b]&mask]) for b,row in groups[i].items()]
            targets.sort(key=lambda x:len(x[1]))
            n=rem[i]
            sums=[1]
            for b,row in targets:
                if len(row)==1:
                    n-=row[0][0]
                    continue
                new=0
                for k,mask in row:new|=sums[-1]<<k
                sums.append(new)
            if n<0 or not ((sums[-1]>>n)&1):return
            good=1<<n
            for b,row in reversed(targets):
                if len(row)==1:break
                sums.pop()
                back=ok=0
                for k,mask in row:
                    t=(good>>k)&sums[-1]
                    if t:ok|=mask;back|=t
                good=back
                if S[b]&ok!=S[b]:
                    S[b]&=ok
                    if not S[b]:return
                    dirty.update(j for j,g in enumerate(groups) if j!=i and b in g)
        k,b=min(((mask.bit_count(),b) for b,mask in enumerate(S) if mask&(mask-1)),default=(0,-1))
        if b<0:return S
        choices=[];M=S[b]
        while M:choices.append(M&-M);M-=M&-M
        random.shuffle(choices)
        for x in choices:
            S[b]=x
            ans=go(S.copy())
            if ans:return ans
            if lim<0:return
    return go([(1<<len(o))-1 for o in opts])
if __name__=='__main__':
    import time
    for j in range(-1,4):print(j,len(templates(j)))
    for l in range(-1,9):
        print('tail',l, list(map(len,topopts(l))))
    for b in range(16,45):
        start=time.time()
        ok=0
        for _ in range(10):
            n=240//b
            ls=[(b,random.randrange(4)) for _ in range(n)]
            ls[0]=(240-(n-1)*b,ls[0][1])
            if attempt(-1,ls,100):ok+=1
        print(b,round(time.time()-start,3),ok)

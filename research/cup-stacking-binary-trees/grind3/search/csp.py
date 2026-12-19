from blocks_search import *
from functools import lru_cache
@lru_cache(None)
def phases(m):
    if m==6:return [list(tops(list(range(8))))]
    if m==7:return [list(tops([0,1,2,4,5,8,9,10,11])),list(tops([3,6,7,12,13,14,15]))]
def search(m,c,R,lim=500):
    top=phases(m)
    opts=[options(R,0,m,t) for t in top]
    vlist=[0]*len(top)+list(range(2**(m-3),2**(m-2)))
    if not all(opts):return
    opts+=[options(R,v,m,None) for v in vlist[len(top):]]
    if not all(opts):return
    rem=[c+m-j for j in R.values()]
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
    S=go([(1<<len(o))-1 for o in opts])
    if S:
        res=[(v,oo[x.bit_length()-1][1]) for v,oo,x in zip(vlist,opts,S)]
        rec={v:x for v,(mv,xs) in res for x,t in xs if v==t}
        moves=[z for v,(mv,xs) in res for z in mv]+[(x,rec[t]) for v,(mv,xs) in res for x,t in xs if v!=t]
        return save(m,c,moves,rec.values())
if __name__=='__main__':
    m,c=map(int,sys.argv[1:3]);random.seed(c*16+m)
    for _ in range(200):
        n=2**(m+1)
        k=random.randint((n+m+c-1)//(m+c),n//(m+c-3))
        js=[0]*k
        for i in range(k*(m+c)-n):
            j=random.choice([j for j in range(k) if js[j]<3])
            js[j]+=1
        R=dict(zip(random.sample(range(2**(m-3),2**(m-2)),k),js))
        print(_,R,flush=True)
        if search(m,c,R):break

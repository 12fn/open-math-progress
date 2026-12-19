"""Play large finite records on real vertices with the independent allocator."""
from collections import defaultdict,Counter
import random
import targets as T
from local import ROOT,blocks,dep,read,embed,play
from finite import Tables,receiver_counts

class Lazy(dict):
    def __missing__(self,key):
        result=Counter(T.template(key)[0].values())
        self[key]=result
        return result

def example(row,tab,rng):
    kind,c,h,m,k,q,_=row
    w=c+(h if kind==1 else 0)
    board=T.Board(h,[1<<(h-3),0,1<<(h-6)][kind],c if kind==1 else None)
    jump=board.jump
    at=board.pos
    def upper(side,delta):
        # Collect concrete stacks on the sending side. Never touch an auxiliary sink.
        ans=defaultdict(list)
        def add(r,template):
            pos,ms=template
            if kind==1 and r==2:
                phi=lambda x: x+1 if x<=0 else embed(x,r)
                for x,y in ms:
                    jump(phi(x),phi(y))
            else:
                board.install(r,ms)
            for x,a in pos.items():
                z=embed(x,r)
                assert at[z]==a and distance_to_leaf(z)==a
                ans[a].append(z)
        def distance_to_leaf(z):
            return h+dep(z)
        if kind==1:
            for H,key in tab.packets(h-5,1+delta,h+1):
                for r in T.descendants(2+side,H-key[1]):
                    add(r,T.template(key))
        if kind==2:
            s=tab.old[2*h-4,3][0]
            for r in T.descendants(2+side,h-5-s):
                add(r,T.old_band(2*h-4,3))
        assert Counter({a:len(v) for a,v in ans.items()})==tab.upper(kind,h,delta)
        return ans
    blockplays=blocks()
    live=[play(dict.fromkeys(range(1,16),1),ms) for ms in blockplays]
    # Reserve the *last* groups in each half for receivers.
    for side in (1,0):
        delta=2*side-1 if kind==1 else 0
        assign=tab.plan(row,delta)
        counts=receiver_counts(row,delta)
        start=((3+side)<<(h-4))-q
        targets=[[],[]]
        for i,n in enumerate(counts):
            for root in range(start,start+n):
                board.install(root,blockplays[i])
                for x in live[i]:
                    targets[3-dep(x)].append(embed(x,root))
            start+=n
        assert len(targets[0])+len(targets[1])==k
        top=upper(1-side,delta)
        for a in sorted(top,reverse=True):
            dest=sorted(targets[0],key=at.__getitem__)
            for i,z in enumerate(top[a]):
                jump(z,dest[i%len(dest)])
        donors=iter(T.descendants(3-side,h-1-m))
        for j in (0,1):
            bins=defaultdict(list)
            for z in targets[j]:
                bins[w-j-at[z]].append(z)
            g,n,r,runs=assign[j]
            stock=[[] for i in range(4)]
            for i in range(g):
                pos,ms=T.template((2*h-j,m,n+(i>=g-r),20))
                root=next(donors)
                board.install(root,ms)
                for x in pos:
                    stock[m-dep(x)].append(embed(x,root))
            rng.shuffle(runs)
            for d,repeat,vec in runs:
                for _ in range(repeat):
                    z=bins[d].pop()
                    for pool,num in zip(stock,vec):
                        for _ in range(num):
                            jump(pool.pop(),z)
                    assert at[z]==w-j
                    if kind==1:
                        jump(z,-1)
            assert not any(stock) and not any(bins.values())
        assert next(donors)==((4-side)<<(h-1-m))-(q>>(m-3))
    if kind==1:
        assert board.sent==(2<<h)+1 and board.n==2<<h and not any(at)
    else:
        assert sum(at)==board.end-board.low
        assert board.n+2*k==sum(at)
        assert all(not a or a+h-dep(x)==w for x,a in enumerate(at))
    print('record',row[:6],board.n,'moves',flush=True)

if __name__=='__main__':
    rng=random.Random(149715)
    T.init()
    tab=Tables(T.OLD,{},Lazy())
    # Membership for the packet recursion must reflect files on disk.
    class Bank(Lazy):
        def __contains__(self,key):
            return key in T.BANK
    tab.bank=Bank()
    for kind,f in [(0,'bands'),(1,'xs'),(2,'sevens')]:
        data=read(ROOT/(f+'.gz'))
        for h in (21,22 if kind!=2 else 21):
            row=rng.choice([r for r in data if r[2]==h])
            assert row[0]==kind
            example(row,tab,rng)
        del data

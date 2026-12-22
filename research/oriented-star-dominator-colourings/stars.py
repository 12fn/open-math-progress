"""Enumerate proper set partitions, then test orientations by the definition."""
from collections import Counter

def check(m,k):
    n=1+m*k
    parent=[None]+[i if i%k else 0 for i in range(n-1)]
    def proper(v,blocks):
        if v==n:
            yield tuple(blocks)
            return
        for i,b in enumerate(blocks):
            if not (b>>parent[v]&1):
                blocks[i]=b|(1<<v)
                yield from proper(v+1,blocks)
                blocks[i]=b
        blocks.append(1<<v)
        yield from proper(v+1,blocks)
        blocks.pop()
    patterns=sorted(proper(1,[1]),key=len)
    # Bit i-1 set means the arc to i is outward.
    dist=Counter()
    mixed=[]
    for mask in range(1<<(n-1)):
        out=[0]*n
        incoming=[0]*n
        for i in range(1,n):
            a,b=parent[i],i
            if not (mask>>(i-1)&1):
                a,b=b,a
            out[a]|=1<<b
            incoming[b]|=1<<a
        # Under the literal open reading a zero mask cannot contain any block.
        assert 0 in out
        needs=sorted(set(out)-{0},key=int.bit_count)
        colors=next(len(p) for p in patterns if
                    all(any((s&b)==b for b in p) for s in needs))
        dist[colors]+=1
        if out.count(0)>1 and incoming.count(0)>1:
            mixed.append((colors,mask))
    q,r=divmod(k,4)
    h=m*q+[0,1,1,m][r]
    low=h+(1 if k==1 or (m==1 and k in (2,5)) else 2)
    high=n-max(0,m-2)
    print(m,k,len(patterns),sorted(dist.items()),'mixed max example',
          next((m0 for val,m0 in mixed if val==high),None))
    assert (min(dist),max(dist))==(low,high)
if __name__=='__main__':
    for m in range(1,10):
        for k in range(1,9//m+1):
            check(m,k)

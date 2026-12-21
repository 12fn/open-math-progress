"""Test the generator from its output. The universal proof is in proof.md."""
from itertools import combinations
from math import isqrt
from design import starters,maximum,blocks

if not __debug__:raise RuntimeError('Assertions required')

def divisors(v):
    for d in range(1,isqrt(v)+1):
        if v%d==0:
            yield d
            if v//d!=d:yield v//d

def test(v,s,develop):
    k=maximum(v,s)
    h=v//2
    # Inspect the actual three pairs, recovering distances and arc starts.
    used=[0]*(h+1)
    full=(1<<s)-1
    masks={1:full,s:1}
    count=short=0
    for step,n,T in starters(v,s):
        assert step>0 and s%step==0 and n>0
        assert len(set(T))==3 and min(T)>=0 and max(T)<v
        a,b,c=sorted(T)
        assert max(b-a,c-b,v+a-c)<=v-k
        count+=n
        if step not in masks:masks[step]=full//((1<<step)-1)
        if n*step!=v:
            assert 3*n*step==v and b-a==c-b==v//3
            # Each such translate has three starts in its shorter-arc class.
            short+=n
            I=[(a,b)]
        else:I=combinations(T,2)
        for x,y in I:
            d=(y-x)%v
            if d>h:x,d=y,v-d
            bits=masks[step]<<(x%step)
            assert not used[d]&bits
            used[d]|=bits
    assert 6*count==v*(v-1) and used[1:]==[full]*h
    if v%18 in (9,15) and s%3:
        assert short*3*s==v*(s%3)
    if develop:
        pairs=set()
        system=set()
        for T in blocks(v,s):
            a,b,c=U=tuple(sorted(T))
            assert 0<=a<b<c<v and max(b-a,c-b,v+a-c)<=v-k
            system.add(U)
            for p in combinations(U,2):
                assert p not in pairs
                pairs.add(p)
        assert len(pairs)==v*(v-1)//2
        for U in system:
            assert tuple(sorted((x+s)%v for x in U)) in system

if __name__=='__main__':
    orders=trials=developed=0
    for v in range(37,3600):
        if v%6 not in (1,3):continue
        orders+=1
        for s in divisors(v):
            test(v,s,v<360)
            trials+=1
            developed+=int(v<360)
    print(orders,'orders,',trials,'order-divisor pairs,',developed,'full developments.')

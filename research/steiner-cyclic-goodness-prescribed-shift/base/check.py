from design import starters,blocks
from itertools import combinations
from collections import Counter

def check(v,develop):
    k=(5*v+19)//18
    def distances(T):
        for x,y in combinations(T,2):
            d=(y-x)%v
            if 2*d>v:d,x=v-d,y
            assert 0<2*d<v
            yield d,x
    pairs=Counter()
    m=3 if v%18 in (9,15) else 1
    for step,count,T in starters(v):
        assert len(set(T))==3 and min(T)>=0 and max(T)<v
        if count*step!=v:
            assert T==(0,v//3,2*v//3) and count*3==v and step==m==1
            pairs[v//3,0]+=1
            continue
        assert m%step==0
        for d,x in distances(T):
            for i in range(0,m,step):pairs[d,(x+i)%m]+=1
        assert max(d for d,_ in distances(T))>=k
    assert len(pairs)==m*(v//2) and max(pairs.values())==1,v
    if develop:
        seen=set()
        for T in blocks(v):
            a,b,c=sorted(T)
            assert max(b-a,c-b,v+a-c)<=v-k
            for p in combinations((a,b,c),2):
                assert p not in seen
                seen.add(p)
        assert len(seen)==v*(v-1)//2

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable asserts')
    for v in range(37,3600):
        if v%6 in (1,3):check(v,v<360)
    print('Checked all admissible orders 37 through 3597, full development through 357.')

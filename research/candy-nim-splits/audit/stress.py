from collections import Counter,defaultdict
from itertools import combinations,groupby
from random import Random
from functools import reduce
from operator import xor
rng=Random(27523)
def nim():
    for i in range(1000):
        width=rng.choice([1,6,31,64,128,257,1024])
        vals=[rng.getrandbits(width) for _ in range(rng.randrange(1,10))]
        if i%2:
            a=max(vals);vals=[0]*len(vals)
            for j in range(width):
                vals[rng.randrange(len(vals))]|=a&(1<<j)
        x=reduce(xor,vals)
        counts=Counter(j for j in range(width) for v in vals if v>>j&1)
        assert sum(vals)-x==sum((c-c%2)<<j for j,c in counts.items())
        assert (x==sum(vals))==(max(counts.values(),default=0)<=1)
        for idx,v in enumerate(vals):
            if v:
                w=rng.randrange(v)
                assert x^v^w==reduce(xor,vals[:idx]+[w]+vals[idx+1:])
        if x:
            assert any((v^x)<v for v in vals)
        b=sum(vals)+rng.randrange(1,200)
        limit=1<<b.bit_length()
        for c in [limit,limit+1,limit*2-1,limit<<1024]:
            for p in [[x,b,c],vals+[b,c]]:
                s=reduce(xor,p)
                assert [(v,v^s) for v in p if v^s<v]==[(c,x^b)]
    # Apply a forced initial move to every eligible six-bit position.
    table={}
    for line in open('nim.p'):
        n,w,*p=map(int,line.split())
        table[tuple(p)]=n-2*w
    def get(p):
        return table[tuple(sorted(x for x in p if x))]
    checked=0
    for line in open('nim.rows'):
        base,*opt=line.split('|')
        a,b,c,v,w,*_=map(int,base.split())
        if c<1<<b.bit_length():continue
        d=a^b
        assert get([a,b,d])-(c-d)==v
        for part in opt:
            assert get(list(map(int,part.split()))+[b,d])-(c-d)==w
        checked+=1
    print('Forced starts',checked)
    for a,b,d,loss in [(12,20,24,2),(24,40,48,10),(24,41,49,2)]:
        assert a^b==d
        assert get([a,b,d])-get([a&-a,a-(a&-a),b,d])==loss
        for c in [1<<b.bit_length(),2**65-1,2**2048]:
            for p in [[a,b,c],[a&-a,a-(a&-a),b,c]]:
                x=reduce(xor,p)
                assert [(v,v^x) for v in p if v^x<v]==[(c,d)]
    fails=defaultdict(list);types=Counter();drops=Counter();sizes=Counter()
    bell=[1,1,2,5,15,52]
    with open('nim.rows') as f,open('ranges.txt','w') as out:
        for a,b,c in combinations(range(64),3):
            row,*opt=f.readline().split('|')
            i,j,l,v,w,neg,zero,pos=map(int,row.split())
            assert (i,j,l)==(a,b,c)
            assert neg+zero+pos==bell[a.bit_count()]-1
            assert (w==-999)==(a.bit_count()<2)==(len(opt)==0)
            for part in opt:
                p=list(map(int,part.split()))
                assert sum(p)==reduce(xor,p)==a and len(p)>1
            typ='N' if a^b^c else 'P'
            types[typ,a.bit_count()]+=1
            if opt and v>w:
                assert not (zero or pos)
                fails[typ,a,b].append(c)
                drops[typ,v-w]+=1
                sizes[typ,a.bit_count()]+=1
        assert f.read()==''
        for key,lst in sorted(fails.items()):
            groups=[list(g) for _,g in groupby(enumerate(lst),lambda p:p[0]-p[1])]
            print(*key,*(str(g[0][1]) if len(g)==1 else f'{g[0][1]}-{g[-1][1]}' for g in groups),file=out)
        for stats in (types,drops,sizes):
            print(sorted(stats.items()));print(sorted(stats.items()),file=out)
    assert sum(1 for _ in open('nim.p'))==356357
nim()
print('Passed stress checks')

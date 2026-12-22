from itertools import zip_longest
from functools import reduce
from operator import xor
from csv import reader
with open('nim.rows') as own,open('../games.csv') as src:
    r=reader(src);assert next(r)==('a,b,c,xor,V,splits,bestV,bestSplit,worse,equal,better'.split(','))
    for n,(line,row) in enumerate(zip_longest(own,r),1):
        base,*best=line.split('|')
        a,b,c,v,w,l,t,g=map(int,base.split())
        assert list(map(int,row[:6]))==[a,b,c,a^b^c,v,l+t+g]
        assert list(map(int,row[8:]))==[l,t,g]
        if best:
            assert w==int(row[6])
            assert row[7] in {'+'.join(reversed(p.split())) for p in best}
        else:assert row[6:8]==['','']
    print(n,'matched games')
with open('nim.p') as own,open('../positions.txt') as src:
    lookup={}
    for line in own:
        s,w,*p=map(int,line.split())
        assert tuple(p) not in lookup
        lookup[tuple(p)]=(s,w)
    last=-1
    for n,line in enumerate(src,1):
        s,w,*p=map(int,line.split())
        assert last<=s==sum(p) and reduce(xor,p,0)==0 and 0<=w<=s
        assert all(0<x<64 for x in p) and sorted(p,reverse=True)==p
        assert lookup.pop(tuple(reversed(p)))==(s,w)
        last=s
    assert not lookup
    print(n,'matched positions')

# Comparison only. Not imported by any independent tests.
import sys
import review
from random import Random
sys.path.insert(0,'..')
import count,check
assert check.TABLE==review.table
raw={}
for line in open('raw.out'):
    m,n,id_,c,x,y,v=map(int,line.split())
    if id_==-1:raw[m,n]=(c,x,y)
counted=0
for line in open('../brute.out'):
    if len(line.split())==5 and line.split()[0].isdigit():
        m,n,c,x,y=map(int,line.split())
        assert raw[m,n]==(c,x,y)
        counted+=1
assert counted==47
rng=Random(13597)
cases=set(raw)|{(m,n) for m in range(1,61) for n in range(1,17)}
cases.update((rng.randint(1,500),rng.randint(1,500)) for _ in range(500))
cases.update((m,n) for m in (1,2,3,4,5,6,7,8,9,1000,1001,1002) for n in (1,2,3,4,5,9999,10000))
for m,n in sorted(cases):
    assert count.counts(m,n)==review.formula(m,n)
    assert count.one_colour(m,n)==review.F(m,n)
for m in range(4,251):
    for d in range(m//3+2):
        assert count.missing_sets(m,d)==review.M(m,d)
print('matched',counted,'author brute records,',len(cases),'formula cases, Table 1 and missing-set checks')

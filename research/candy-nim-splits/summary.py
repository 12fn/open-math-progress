"""Read and tabulate a complete size-63 run, including the unsplittable rows."""
from csv import DictReader,DictWriter
from collections import Counter,defaultdict
from itertools import combinations,groupby
from math import comb

def runs(L):
    for _,g in groupby(enumerate(L),key=lambda p:p[1]-p[0]):
        seq=[x for _,x in g]
        yield str(seq[0]) if len(seq)==1 else f'{seq[0]}-{seq[-1]}'

with open('games.csv') as f:
    data=[{k:(v if k=='bestSplit' or not v else int(v)) for k,v in row.items()}
          for row in DictReader(f)]
assert len(data)==comb(64,3)
for (a,b,c),g in zip(combinations(range(64),3),data):
    assert (a,b,c,a^b^c)==tuple(g[i] for i in ('a','b','c','xor'))
    assert g['splits']==max(0,[1,1,2,5,15,52,203][a.bit_count()]-1)
    assert g['splits']==g['worse']+g['equal']+g['better']
    if g['splits']:
        assert (g['bestV']<g['V'])==(g['worse']==g['splits'])
        assert (g['bestV']>g['V'])==bool(g['better'])
        assert (g['bestV']-g['V'])%2==0
bad=[g for g in data if g['splits'] and g['bestV']<g['V']]
with open('failures.csv','w') as f:
    wr=DictWriter(f,fieldnames=list(data[0]))
    wr.writeheader()
    wr.writerows(bad)
for label,grp in [('P',[g for g in data if not g['xor']]),
                  ('N positive',[g for g in data if g['xor'] and g['a']]),
                  ('zero pile',[g for g in data if not g['a']])]:
    d=[g for g in grp if g['splits']]
    fail=[g for g in d if g['bestV']<g['V']]
    print(label,'total',len(grp),'eligible',len(d),'cuts',sum(g['splits'] for g in d),
          'lose',len(fail),'tie',sum(g['bestV']==g['V'] for g in d),
          'gain',sum(g['bestV']>g['V'] for g in d))
    if not fail: continue
    for key,fn in [('smallest',lambda g:g['a']),('bits',lambda g:g['a'].bit_count()),
                   ('drop',lambda g:g['V']-g['bestV'])]:
        print(key,sorted(Counter(map(fn,fail)).items()))
    print('least total',min(fail,key=lambda g:sum(g[x] for x in 'abc')))
    print('least c',min(fail,key=lambda g:g['c']))
    print('max drop',max(fail,key=lambda g:g['V']-g['bestV']))
    print('all failures by a,b and ranges of c')
    groups=defaultdict(list)
    for g in fail:
        groups[g['a'],g['b']].append(g['c'])
    for pair,L in groups.items(): print(*pair,','.join(runs(L)))
print('Remark 10.3',next(g for g in data if (g['a'],g['b'],g['c'])==(31,42,53)))

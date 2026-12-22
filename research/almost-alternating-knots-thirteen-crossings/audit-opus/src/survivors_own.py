"""Recheck every planar congruence survivor in the author's b3..b11 with my own medial code: Jones, HOMFLY, then volume."""
import json,collections,itertools,networkx as nx,regina as R,snappy
from own_moves import *
src=open('compare.py').read()
exec(src[src.index('def medial(E)'):src.index('C=collections')])
D=json.load(open('own_rows.json'))
def both(pd):
    L=R.Link.fromPD([list(x) for x in pd]);M=R.Link(L);M.reflect();return [(str(X.jones()),X) for X in(L,M)]
C=collections.Counter();dm={};kk={};knots=set();hits=collections.defaultdict(set);n=0
for v in range(3,12):
    hp=list(itertools.combinations(range(v),2))[1:]
    for l in open('../../b%d'%v):
        q=l.split();s=int(q[2]);assert q[3]=='0';n+=1
        E=tuple(zip([p for i,p in enumerate(hp) if s>>i&1],map(int,q[4:]),strict=True));k=q[1].split('/')[0]
        if E not in dm:
            p=medial(dict(E));dm[E]=p if p in(None,'link') else (p,both(p))
        if dm[E] is None:C['nonplanar']+=1;continue
        knots.add(k)
        if dm[E]=='link':C['link']+=1;continue
        p,I=dm[E]
        if k not in kk:kk[k]=both(json.loads(D[k]['pd_notation']))
        ij=[(x,y) for a,x in I for b,y in kk[k] if a==b]
        if not ij:C['Jones differs']+=1;continue
        if all(x.homflyAZ()!=y.homflyAZ() for x,y in ij):C['HOMFLY differs']+=1;continue
        hits[k].add(E)
        C['Jones and HOMFLY agree']+=1
print('rows',n,dict(C),'planar target knots',len(knots))
g=0
for k in hits:
    V=float(snappy.Link(json.loads(D[k]['pd_notation'])).exterior().volume());S=set()
    for E in hits[k]:
        try:S.add(round(float(snappy.Link([list(x) for x in dm[E][0]]).exterior().volume()),3))
        except Exception as e:S.add(str(e)[:30])
    print(k,'vol',round(V,3),'candidates',len(hits[k]),'volumes',sorted(S,key=str), '' if all(type(x)==float and abs(x-V)>.01 for x in S) else '  <<<<<')

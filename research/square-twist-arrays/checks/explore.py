"""Exploratory two-twist counts for CONJECTURES.md, outside the proof."""
from fractions import Fraction as F
from itertools import product
from arrays import mirror


def explore(k,g):
    a,_=mirror([k+1+g],[],k,(k+1,)*4)
    count=0
    for word in product((-1,1),repeat=7):
        signs=dict(zip(a.bits,word))
        witness=a.witness(signs)
        if witness is not None:
            # Direct check of the returned pair comparisons.
            def below(x,y):
                return witness[x,y] if x<y else not witness[y,x]
            assert all(below(x,y)==(signs[i]==s)
                       for (x,y),(i,s) in a.polarity.items())
            for c in a.cells:
                assert sorted(sum(below(x,y) for y in c if x!=y)
                              for x in c)==list(range(len(c)))
            for x,y,z in a.tort:
                assert below(x,z)==below(y,z)
            for x,y,u,v in a.tt:
                assert (below(x,u)==below(y,u))==(below(x,v)==below(y,v))
            count+=1
        w,h,e,j,u,b,v=word
        expect=u!=v and (g+k-1>=1/k or (j if u==h else b)!=h)
        if expect!=(witness is not None):
            raise AssertionError((k,g,word,expect))
    print('k',k,'g',g,'count',count,flush=True)


if __name__=='__main__':
    for k in map(F,['11/10','6/5','7/5','3/2','2']):
        edge=1/k-k+1
        for g in sorted({F(1,4),F(1,2),F(3,4),edge,edge-F(1,100),edge+F(1,100)}):
            if 0<g<1:
                explore(k,g)

"""Literal certificate inventories and numeric checks outside the main verifiers."""
from cases import *
from inventory import counts
from collections import Counter
from math import isqrt
import re

def main():
    expected=counts()
    assert sorted(expected)==list(range(38,53))
    conj=(root/'CONJECTURES.md').read_text()
    for k in range(38,42):
        n,r=expected[k]
        assert f'| {k} | {n:,} | {r:,} |' in conj
    for low,hi in [(38,41),(42,52)]:
        ns,rs=zip(*(expected[k] for k in range(low,hi+1)))
        print('K range',low,hi,'population',sum(ns),'new keys',sum(rs))
    old=sum([table('../grind2/'+f+'.txt') for f in ['chains','more','last']],[])
    assert len(old)==4381
    for left,right,a,p,d in old:
        assert 3<=a<=255 and a%2 and 0<p<d<=1<<22
        assert 0<2*((a*p)%d)<=d and 5*(1<<38)*((a*p)%d)>a*d
    q=688650664411
    assert all(q%i for i in range(2,isqrt(q)+1)) and gcd(q,163)==1
    nu=F(q,2**37)
    assert 5<nu<F(28,5) and F(50105,10000)<=nu<=F(50106,10000)
    assert table('chain.txt')==[(0,163,123,8265,114688)]
    assert divmod(163*28195,114688)==(40,8265) and -40%163==123
    # The spurious relaxed pair tie in CONJECTURES.md
    a=163;T=2;R=(T*123-1)%a
    theta=(T*F(8265,114688)-F(3,2))*nu/a+F(3,4)
    assert 0<=theta<=1 and a>T*nu and (2*R-1)%a==0
    assert len(table('ten.txt'))==35
    for e,choices,pairs,rows,distinct,sizes in [
        (11,19305,69,39,14,{0:686,20:469,21:8,22:1}),
        (12,35490,90,56,18,{0:920,20:539,21:7,22:1,5446:2})]:
        suffix='' if e==11 else '12'
        assert Counter(r[0] for r in table('affine'+suffix+'.txt'))==sizes
        sp=table('special'+suffix+'.txt')
        assert len(sp)==len(set(r[:2] for r in sp))==rows
        assert len(set(r[2:] for r in sp))==distinct
        data=table(('eleven' if e==11 else 'twelve')+'.txt')
        a=1<<(e-2)
        ch=[(c,((4*c*q+h)//5*pow(q,-1,a))%a) for q,mu,*row in data for c,h in zip(row[::2],row[1::2])]
        assert len(ch)==choices and len(set(ch))==pairs
        print(e,len(data),'groups',choices,'choices',pairs,'pairs',rows,'cases',distinct,'distinct formulas')
    audit=Path('AUDIT.md').read_text()
    for N in range(50,56):assert f'| {N} | {5<<(N-1):,} |' in audit
    for link in re.findall(r'\]\(([^)]+)\)',audit):assert Path(link).exists(),link
    print('Literal data checks passed')
if __name__=='__main__':main()

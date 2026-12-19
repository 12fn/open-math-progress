"""Check cross-references, printed tables, and some hand inequalities."""
from data import data, records

from math import isqrt
from fractions import Fraction as F
from pathlib import Path
lines=Path('../proof.md').read_text().splitlines()
prior=Path('../audit-astra/input.sha256').read_text().splitlines()
now=Path('input.sha256').read_text().splitlines()
for file in ('small.txt','affine.txt','chains.txt','divisor.txt','edge.txt','five.txt','check_divisor.cpp','../proof.md','../lemmaX/proof.md'):
    row,=[x for x in now if x.split()[1]=='../'+file]
    assert row in prior
print('unchanged files agree with first audit')
for e,start,stop in [(4,1154,1163),(5,1485,1495),(6,1756,1773),(7,1948,1963),
                     (8,2102,2109),(9,2363,2372),(10,2567,2582)]:
    items=[]
    for line in lines[start-1:stop]:
        fields=[x.strip().replace('$','') for x in line.strip('|').split('|')]
        if e==4:
            A,b,mus,action=fields
            if not action.startswith('affine case'):continue
            ids=action.split()[-1]
        else:ids,A,b,mus=fields
        if '–' in ids:
            i,j=map(int,ids.split('–'));ids=range(i,j+1)
        else:ids=list(map(int,ids.split(',')))
        phases=list(map(int,mus.split(',')))
        assert list(ids)==list(range(len(items),len(items)+len(phases)))
        items.extend((int(A),int(b),mu) for mu in phases)
    assert data(e)['CASES']==items
    print('e',e,'matched',len(items),'displayed certificate cases')
for e,K,j in [(6,16,15),(7,17,16),(8,18,17),(9,20,19),(10,22,21)]:
    a=1<<(e-2);rad=9<<(e-6);s=e+1;C=[3,7,7,7,27][e-6]
    assert 1<<s>10*rad and (1<<(s-1))<=10*rad
    assert F((1<<s)+2,1<<j)+F((1<<s)+rad,1<<K)<(F(5,a)-F(1,1<<K))/10-F(1,1<<K)
    assert (10-F(1,a))/5-F(1,a)>1+F(C,5*a)
    assert min(rad*F(4,a),F(40,10)-F(1,10*a))-F(1,a)>2+F(C,5*a)
    assert (F(5*3,5*a)-F(1,a))>F(1,a)
    for k in range(e-2):
        for c in ([3] if e==6 else [3,7] if e<10 else [7,13,27]):
            if e==10 and (k==7 or k==6 and c==27):
                assert min(F(c*(1<<k),5*a)%1,F(-c*(1<<k),5*a)%1)>=F(3,10)
                assert F(3,10)*5*(1<<14)>4*(1<<k)+1
            else:assert F(c*(1<<k),5*a)<=F(7,10)
print('large-index inequalities and corrected small-k cutoff pass')
# A real prefix in the omitted subcase of the estimate on proof.md line 2430.
p=2748779074579
assert all(p%d for d in range(2,isqrt(p)+1))
n=p<<10
M=49
assert 5*2**M<n and 5*n<28*2**M and (27,-127) in data(10)['CHOICES'][p%1280][M%4]
x,y=256,(4*27*p-127)//5
z=n-x-y
for _ in range(27):
    assert x<min(y,z) and y!=z
    x,z=2*x,z-x
for _ in range(6):
    assert x<min(y,z) and y!=z
    if y<z:y,z=2*y,z-y
    else:y,z=y-z,2*z
assert (5<<14)*x<n<(5<<15)*x and x<min(y,z)
print('line 2430, q',p,'M',M,'state',x,y,z,'n/x',F(n,x))
# Check old and new deletion witnesses by direct row evaluation.
rows=[(row,bad) for e,f,i,row,bad in records() if f in ('chains','more','last')]
for q,before,after in [(1438594603,3096,3097),(5368983043,3097,4003),(687200855947,4003,4381),
                       (688650664411,4381,4381),(689402350411,0,4381)]:
    B=1<<(q.bit_length()-3)
    assert all(q%d for d in range(2,isqrt(q)+1))
    active=[(i,row) for i,(row,bad) in enumerate(rows[:after],1) if row[0]*B<=10000*q<=row[1]*B]
    hits=[i for i,row in active if all((q-b*B)%h for h,b in rows[i-1][1])]
    assert all(i>before for i in hits)
    assert bool(hits)==(q!=688650664411)
    print('q',q,'using',after,'rows','in-band',len(active),'hits',hits[:6])

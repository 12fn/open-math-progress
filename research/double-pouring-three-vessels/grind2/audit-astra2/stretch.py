"""Additional direct tests of Section 6 well beyond machine word sizes."""
from literal import safe
from data import records
from samples import fits, triple, run
from random import Random
from math import isqrt
rng=Random(3773)
rows=[(row,ex) for e,f,i,row,ex in records() if f in ('chains','more','last')]
for q in (11,41,43,1438594603,5368983043,687200855947,689402350411):
    assert all(q%d for d in range(2,isqrt(q)+1))
    j=q.bit_length()-3
    B=1<<j
    i=3097 if j<30 else 4003 if j<37 else 4381
    options=[row for row,ex in rows[:i] if fits(row,ex,q,B)]
    assert options
    states=[triple(rng.choice(options),q,B,m-j) for m in range(max(j,12),55)]
    assert all(run(states))
    for m in (80,160):
        _,n,a,b=triple(rng.choice(options),q,B,m-j)
        assert safe(n,a,b,m)
    print('q',q,'passing rows',len(options),'M',max(j,12),'through 54 plus 80 and 160 passed',flush=True)

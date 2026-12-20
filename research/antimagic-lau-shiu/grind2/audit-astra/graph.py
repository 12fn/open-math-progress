"""Graph and label checks independent of all grind2 code."""
from pathlib import Path
from itertools import chain
from json import loads

ROOT = Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError('Run the audit with assertions enabled')

def records(name):
    with (ROOT / 'lab' / (name+'.jsonl')).open() as f:
        for line in f:
            yield loads(line)

def sums(rows):
    # Matching labels lie in the first column. Spokes are interleaved.
    left = [r[0]+sum(r[1::2]) for r in rows]
    right = [r[0]+sum(r[2::2]) for r in rows]
    strips = list(map(sum,zip(*rows)))[1:]
    return left, right, [x+y for x,y in zip(strips[::2],strips[1::2])]

def verify(a,b,m,rows,k=3,relaxed=False):
    assert all(type(x) is int and x>0 for x in (a,b,m,k))
    rows=list(rows)
    q=a*b*(2*m+1)
    assert len(rows)==a*b and all(len(r)==1+2*m for r in rows)
    labels=list(chain.from_iterable(rows))
    assert all(type(x) is int for x in labels)
    if relaxed:
        surplus=0
        for i,x in enumerate(sorted(labels),1):
            surplus+=x-i
            assert surplus>=0
        assert surplus==0
    else:
        seen=bytearray(q+1)
        for z in labels:
            assert 1<=z<=q and not seen[z]
            seen[z]=1
    palette=set()
    types=[]
    for i in range(0,a*b,b):
        u,v,x=sums(rows[i:i+b])
        assert all(l!=r for l,r in zip(u,v))
        group=set(x)
        assert group.isdisjoint(u) and group.isdisjoint(v)
        palette.update(u,v,x)
        if k==3:
            assert len(group)==1
            types.append(x[0])
    assert len(palette)==k, palette
    return sorted(palette),types

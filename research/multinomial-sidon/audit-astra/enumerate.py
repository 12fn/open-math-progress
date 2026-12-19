"""Independently enumerate compositions by cuts, and report sum-collision statistics."""
from collections import defaultdict
from math import factorial,prod
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

def rows(n):
    vals=set()
    count=parts=0
    f=[factorial(i) for i in range(n+1)]
    for cuts in range(1<<(n-1)):
        # Add the compulsory cut after unit n.
        mask=cuts|(1<<(n-1))
        lengths=[]
        left=0
        while mask:
            right=(mask&-mask).bit_length()
            lengths.append(right-left)
            left=right
            mask&=mask-1
        q,r=divmod(f[n],prod(f[k] for k in lengths))
        assert r==0
        vals.add(q)
        count+=1
        parts+=lengths==sorted(lengths)
    v=sorted(vals)
    pairs=defaultdict(list)
    for i,j in combinations_with_replacement(range(len(v)),2):
        pairs[v[i]+v[j]].append((i,j))
    edges=[tuple(sorted(set(a+b))) for group in pairs.values() for a,b in combinations(group,2)]
    assert len(edges)==len(set(edges)) and all(3<=len(e)<=4 for e in edges)
    spans=[e[-1]-e[0] for e in edges]
    print(n,'compositions',count,'partitions',parts,'values',len(v),'pair sums',len(pairs),
          'triples',sum(len(e)==3 for e in edges),'quadruples',sum(len(e)==4 for e in edges),
          'span>64',sum(d>64 for d in spans),'max span',max(spans),flush=True)
    return v,edges

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        v,edges=rows(n)
        Path(f'values{n}').write_text(''.join(f'{x}\n' for x in v))

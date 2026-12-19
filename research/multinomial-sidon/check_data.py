"""Audit universe and hypergraph sizes via repeated positive differences."""
from itertools import combinations
from collections import defaultdict
from math import comb
from pathlib import Path
import sys

def count(n):
    values=[{1}]
    for m in range(1,n+1):
        values.append({comb(m,j)*a for j in range(1,m+1) for a in values[m-j]})
    by_gap=defaultdict(list)
    for a,b in combinations(sorted(values[n]),2):
        by_gap[b-a].append((a,b))
    supports={frozenset(p+q) for group in by_gap.values()
              for p,q in combinations(group,2)}
    if any(len(s) not in (3,4) for s in supports):
        raise ValueError('unexpected support')
    triples={s for s in supports if len(s)==3}
    small=triples|{s for s in supports if len(s)==4 and
                   all(frozenset(t) not in triples for t in combinations(s,3))}
    return len(values[n]),len(set().union(*small)),len(small)

if __name__=='__main__':
    rows=Path(sys.argv[1]).read_text().splitlines()
    if len(rows)!=4:
        raise ValueError("bad row count")
    for n,line in enumerate(rows,17):
        if (n,*count(n))!=tuple(map(int,line.split())):
            raise ValueError("wrong instance statistics")
        print("OK order, values, active, minimal supports:",line)

"""Two independent exact checks of the counts in certificates/counts.json. No simulation."""
import json, sys
from pathlib import Path
from math import comb, factorial, prod
from itertools import combinations_with_replacement
from collections import Counter

def sorted_bin_counts(n):
    # Assign bin numbers (1-based) to agents in increasing order of U.
    out = Counter()
    for bins in combinations_with_replacement(range(1,n+1),n):
        ways = factorial(n)//prod(factorial(x) for x in Counter(bins).values())
        # Apply the two inequalities of Lemma 6 in rank order.
        cuts = sum(bins[k-1]<=k<bins[k] for k in range(1,n))
        splits = sum(k==b for k,b in enumerate(bins,1))
        if splits!=cuts+1:
            raise ValueError('segment identity')
        out[cuts+splits]+=ways
    return dict(out)

def verify(rows):
    if set(rows)!=set(map(str,range(1,41))):
        raise ValueError('row keys')
    # Remove assignments having an earlier first return, then convolve blocks.
    first = {}
    counts = {0:{0:1}}
    for n in range(1,41):
        first[n]=n**n-sum(comb(n,k)*first[k]*(n-k)**(n-k) for k in range(1,n))
        counts[n]=Counter()
        for k in range(1,n+1):
            for j,v in counts[n-k].items():
                counts[n][j+1]+=comb(n,k)*first[k]*v
        row={2*j-1:v for j,v in counts[n].items()}
        if n<=8 and row!=sorted_bin_counts(n):
            raise ValueError('rank enumeration')
        if rows[str(n)]!={str(m):v for m,v in row.items()} or sum(row.values())!=n**n:
            raise ValueError(f'bad row {n}')
        for j,v in counts[n].items():
            if v*factorial(n-j)!=factorial(n-1)*j*n**(n-j):
                raise ValueError('closed form')
    print('PASS. Rank enumeration 1..8, block convolution and formula 1..40.')
    print('n=4',rows['4'])

if __name__=='__main__':
    verify(json.loads(Path(sys.argv[1] if len(sys.argv)>1 else
                           'certificates/counts.json').read_text()))

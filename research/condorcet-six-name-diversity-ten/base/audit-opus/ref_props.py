"""Structural properties of witness domains: peak-pit (every triple has a never-first or never-last
condition), maximality (no permutation can be added keeping the never-condition on every triple), and
whether the domain contains a pair of mutually reversed orders."""
import sys
from itertools import combinations, permutations
from pathlib import Path
def r(w,S): return ''.join(c for c in w if c in S)
def nc_types(local,T):
    return {p for x in T for p in range(3) if all(w[p]!=x for w in local)}
for n in range(6,10):
    D=Path(f'../cert/orders{n}.txt').read_text().split(); labels=''.join(map(str,range(1,n+1)))
    trip=list(combinations(labels,3)); loc={T:{r(w,T) for w in D} for T in trip}
    pp=all(nc_types(loc[T],T)&{0,2} for T in trip)
    Dset=set(D); addable=0
    if n<=8:
        for p in permutations(labels):
            w=''.join(p)
            if w in Dset: continue
            if all(nc_types(loc[T]|{r(w,T)},T) for T in trip): addable+=1
    rev=any(w[::-1] in Dset for w in D)
    print(f'n={n}: peak-pit={pp} addable_orders={"skipped" if n>8 else addable} has_reversed_pair={rev}')

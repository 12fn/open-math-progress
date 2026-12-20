#!/usr/bin/env python3
"""Generate a witness for each possible block by topological orders."""
from itertools import permutations
edges = [(x,x+1) for x in range(9) if x%3!=2] + [(x,x+3) for x in range(6)]
words = {}
for tail in permutations(range(1,9)):
    r = (0,)+tail
    # r[v] gives v's rank. Require each v>0 to have an earlier neighbor.
    if any(all(r[j]>r[v] for j in range(9) if (min(v,j),max(v,j)) in edges)
           for v in range(1,9)):
        continue
    bits = ''.join(str(int(r[i]<r[j])) for i,j in edges)
    def label(i):
        route = (i,i+1,i+4,i+3,i)
        return str(sum(r[a]<r[b] for a,b in zip(route,route[1:])))
    words[''.join(map(label,[0,1,3,4]))] = bits
for w in sorted(words):
    print(w,words[w])

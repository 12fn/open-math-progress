"""Find positive examples inside local survivors. Run after search."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys

def generate(n, s, folder):
    labels = '123456789'[:n]
    sixes = list(combinations(labels, 6))
    keys = [(x,y) for x in range(3) for y in range(3) if x != y]
    for i, line in enumerate(open(Path(folder)/f'{s}-{n}.txt')):
        digits = iter(map(int, line.split()[0]))
        orders = ['']
        for j, z in enumerate(labels):
            filters = []
            for x,y in sorted(combinations(labels[:j], 2), key=lambda p:p[::-1]):
                a,b = keys[next(digits)]
                filters.append((x+y+z, (x+y+z)[a], b))
            orders = [w for u in orders for k in range(j+1)
                      for w in [u[:k]+z+u[k:]]
                      if all(sum(w.index(v)<w.index(x) for v in t)!=p for t,x,p in filters)]
        profile = Counter(len({''.join(x for x in w if x in t) for w in orders}) for t in sixes)
        if min(profile)>=s:
            print(n,s,i,line.split()[0],len(orders),profile,flush=True)
            (Path(sys.argv[2]) / f'orders{n}.txt').write_text(''.join(w+'\n' for w in sorted(orders)))
            return
    raise ValueError("no witness")

for n,s in [(6,45),(7,42),(8,41),(9,39)]:
    generate(n,s,sys.argv[1])

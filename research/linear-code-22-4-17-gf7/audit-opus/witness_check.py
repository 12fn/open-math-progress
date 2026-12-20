# Independent check of cert/G: weight distribution of the [23,4] code and its 22-prefix.
import itertools, sys
rows=[list(map(int,l.strip())) for l in open(sys.argv[1]) if l.strip()]
assert len(rows)==4 and all(len(r)==23 for r in rows)
from collections import Counter
c23=Counter(); c22=Counter()
for m in itertools.product(range(7),repeat=4):
    if not any(m): continue
    w=[sum(m[i]*rows[i][j] for i in range(4))%7 for j in range(23)]
    c23[sum(1 for x in w if x)]+=1; c22[sum(1 for x in w[:22] if x)]+=1
print("n=23 min",min(c23),dict(sorted(c23.items())))
print("n=22 min",min(c22),dict(sorted(c22.items())))
# Griesmer
import math
for d in (16,17):
    print("griesmer k=4 d=%d:"%d, sum(math.ceil(d/7**i) for i in range(4)))

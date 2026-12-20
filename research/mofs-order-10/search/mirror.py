from seed import X
from itertools import product, permutations
for x in X:
 if sum(x[:5])<0:x[:]=[-y for y in x]
def perm(x,r):
 return [x[5*i+r[i][j]] for i in range(4) for j in range(5)]
P=[p for p in permutations(range(5)) if all(p[p[i]]==i for i in range(5)) and sum(p[i]==i for i in range(5))==1]
best=0
for r in product(P,repeat=4):
 Y=[perm(x,r) for x in X]
 l=[(i,X.index(x)) for i,x in enumerate(Y) if x in X]
 if len(l)>best:best=len(l);print(r,l)

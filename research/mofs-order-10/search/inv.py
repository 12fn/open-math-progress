from seed import X
from itertools import product
for x in X:
 if sum(x[:5])<0:x[:]=[-y for y in x]
def perm(x,r):
 return [x[5*i+(r[i]-j)%5] for i in range(4) for j in range(5)]
for r in product(range(5),repeat=4):
 Y=[perm(x,r) for x in X]
 l=[(i,X.index(x)) for i,x in enumerate(Y) if x in X]
 if len(l)>4:print(r,l)

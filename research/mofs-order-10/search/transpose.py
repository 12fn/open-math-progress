from seed import X
from itertools import product, permutations
for x in X:
 if sum(x[:5])<0:x[:]=[-y for y in x]
P=[p for p in permutations(range(5)) if all(p[p[i]]==i for i in range(5)) and sum(p[i]==i for i in range(5))==1]
def find():
 for p,q,r in product(P,P,permutations(range(5))):
  s=(*p,*(10+i for i in r),*(5+r.index(i) for i in range(5)),*(15+i for i in q))
  l=[(i,X.index(y)) for i,x in enumerate(X) if (y:=[x[j] for j in s]) in X]
  yield l,s
if __name__=='__main__':
 best=0
 for l,s in find():
  t=[(i,j) for i,j in l if i<j]
  if len(t)>best:best=len(t);print(s,l)

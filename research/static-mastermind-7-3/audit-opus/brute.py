import random, itertools
random.seed(1)
def good(cols):
    k=len(cols); seen=set()
    for x in itertools.product(range(3),repeat=k):
        key=tuple(sum(1 for i in range(k) if (cols[i]//3**r)%3==x[i]) for r in range(4))+tuple(x.count(a) for a in range(3))
        if key in seen: return False
        seen.add(key)
    return True
cnt=0
for k in (4,5):
  for _ in range(300):
    c=sorted(random.sample(range(81),k)); cnt+=good(c)
print("random good fraction sample",cnt)

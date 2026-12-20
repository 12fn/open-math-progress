import itertools
from collections import Counter
def resp(q,s):
    b=sum(x==y for x,y in zip(q,s)); cq=Counter(q); cs=Counter(s)
    return (b,sum(min(cq[c],cs[c]) for c in cq)-b)
W=list(itertools.product(range(4),repeat=3))
sols=[]
for Q in itertools.combinations_with_replacement(W,3):
    if len({tuple(resp(q,s) for q in Q) for s in W})==64: sols.append(Q)
print(len(sols)); print(sols[:10])

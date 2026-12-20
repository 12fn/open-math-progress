# Recompute small Goddard table cells under the model (B,W), no final guess charged,
# to confirm the definition matches the source table (p.226).
import itertools
from collections import Counter
def resp(q,s):
    b=sum(x==y for x,y in zip(q,s)); cq=Counter(q); cs=Counter(s)
    return (b,sum(min(cq[c],cs[c]) for c in cq)-b)
def g(n,k,maxm=4):
    W=list(itertools.product(range(k),repeat=n))
    R={(q,s):resp(q,s) for q in W for s in W}
    for m in range(0,maxm+1):
        for Q in itertools.combinations_with_replacement(W,m):
            if len({tuple(R[q,s] for q in Q) for s in W})==len(W): return m
    return None
for (n,k,exp) in [(2,2,2),(3,2,2),(4,2,3),(2,3,2),(3,3,3),(4,3,3),(2,4,3),(3,4,4)]:
    print(n,k,g(n,k),"table",exp)

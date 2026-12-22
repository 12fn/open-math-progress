# joint distribution of widths 1..k, prefix test, vs brute
import itertools
from collections import Counter,defaultdict
def av(p): return not any(a>b>c for a,b,c in itertools.combinations(p,3))
for K in (3,5):
    A={(0,(0,)*K):Counter({(0,)*K:1})}
    for n in range(0,9):
        tot=Counter()
        for (h,b),c in A.items():
            if h==0: tot+=c
        br=Counter()
        for p in itertools.permutations(range(n)):
            if av(p): br[tuple(sum(p[i]>p[i+k] for i in range(n-k)) if n>k else 0 for k in range(1,K+1))]+=1
        assert tot==br,(K,n)
        B=defaultdict(Counter)
        for (j,b),c in A.items():
            w=tuple(int(b[i]==1 and sum(b[:i+1])<=j) for i in range(K))
            for e,m in c.items():
                B[j+1,(1,)+b[:-1]][e]+=m
                for h in range(j+1): B[h,(0,)+b[:-1]][tuple(x+y for x,y in zip(e,w))]+=m
        A=B
print('joint widths 1..3 and 1..5, n<=8: agree')

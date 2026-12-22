from check import check,require
from collections import Counter
import gzip,sys
counts=Counter()
with gzip.open(sys.argv[1] if len(sys.argv)>1 else 'cert/sample.gz','rt') as f:
    for line in f:
        n,*edges=line.split()
        E=[tuple(map(int,s.split(','))) for s in edges]
        n,m,t,d,tri=check(E,int(n))
        counts[n,n-t,abs(d),tri]+=1
for key,count in sorted(counts.items()): print(*key,count)

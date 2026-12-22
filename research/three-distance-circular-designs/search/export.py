import itertools
import sys
for line in sys.stdin:
    n,*a=map(int,line.split())
    print(n,*(x%(n-1) for x in itertools.accumulate(a,initial=0)))

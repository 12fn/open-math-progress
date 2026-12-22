import sys
from bfs import table
n,k=map(int,sys.argv[1:])
for h,r in enumerate(table(n,k)):
    if h: print(n,k,h,*r)

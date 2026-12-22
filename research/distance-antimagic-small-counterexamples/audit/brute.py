from itertools import combinations
def ws(a):
    s=set()
    for x,y in combinations(a,2):
        if x+y in s: return False
        s.add(x+y)
    return True
import sys
for n in range(4,8):
    for L in range(n-1,{4:14,5:16,6:18,7:22}[n]+1):
        c=sum(ws((0,)+m+(L,)) for m in combinations(range(1,L),n-2))
        print(n,L,c//2,c%2)

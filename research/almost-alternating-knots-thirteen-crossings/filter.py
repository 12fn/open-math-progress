from itertools import combinations
from collections import Counter
def parse(v,r):
 a,k,s,t,*p=r.split()
 j=iter(map(int,p))
 E={(0,1):1}
 for i,e in enumerate(list(combinations(range(v),2))[1:]):
    if int(s)>>i&1:E[e]=next(j)
 return k,int(t),E

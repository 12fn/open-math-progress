from pathlib import Path
rows=[list(map(int,s.split())) for s in Path('cert/exclusion.txt').read_text().splitlines()]
if [(k,n) for k,n,_,_,_ in rows]!=[(k,n) for k in range(2,21,2) for n in range(k+1,22,2)]:
    raise ValueError('incomplete grid')
if any(not (0<=c<=b<=a) for k,n,a,b,c in rows):raise ValueError('counts')
sums=[sum(row[i] for row in rows) for i in range(2,5)]
if sums!=[1882391298,385428968,185190227]:raise ValueError('transcript totals')
print(*sums)
from collections import Counter
data=[tuple(map(int,s.split())) for s in Path('cert/sample.txt').read_text().splitlines()]
orders,free,threes,det=Counter(),Counter(),Counter(),Counter()
for n,k,d,t,f in data:
    orders[n]+=f
    if t==0:free[n]+=f
    threes[k]+=f
    det[d]+=f
if (orders!={49:12,51:30,55:101,57:131,59:51,61:151,63:54,65:8}
    or free!={59:8,61:5,63:4}
    or threes!={24:30,28:129,30:24,32:311,34:44}
    or det!={32:520,512:18}):
    raise ValueError('sample totals')

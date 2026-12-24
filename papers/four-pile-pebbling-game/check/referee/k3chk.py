# Own k=3 list by plain recursion, compared with ../k3.csv, and thresholds for 3, 5, 6 and 7 piles
from itertools import product
import csv
def parts(m,n,cap):
    if n==1:
        if m<=cap: yield (m,)
        return
    for a in range(min(m,cap),-1,-1):
        if a*n<m: break
        for t in parts(m-a,n-1,a): yield (a,)+t
def layers(k,n,top):
    prev=set()
    for m in range(top+1):
        cur=set()
        for x in parts(m,n,m):
            for i,j in product(range(n),repeat=2):
                if i!=j and x[i]>k:
                    y=list(x);y[i]-=k+1;y[j]+=k
                    if tuple(sorted(y,reverse=True)) in prev: break
            else: cur.add(x)
        yield m,cur; prev=cur
mine={(m,)+x for m,L in layers(3,4,60) if m%2==0 for x in L if not(x[0]==x[1] and x[2]==x[3])}
f={tuple(map(int,r)) for r in list(csv.reader(open('../k3.csv')))[1:]}
print('k3 list equal',mine==f,len(mine),'last',max(mine))
for n,ks in ((3,range(1,7)),(5,range(1,7)),(6,range(1,5)),(7,range(1,4))):
    print(n,[next(m for m,L in layers(k,n,80) if not L) for k in ks])

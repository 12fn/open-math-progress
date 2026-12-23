import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
# exact ranges of Theorem 3 from S-values only: value = min over q-sums; compare with printed conjecture computed by dealing vectors one by one
from math import comb
from functools import lru_cache
f=lambda v:comb(v-2,3)+1+comb(v-3,2)
def conj(n,m):
    if m==n: return 0
    t=n//2;s=[2]*t
    for i in range(m-n-n%2): s[i%t]+=1
    return sum(comb(x,3) for x in s)+(n%2)*(1+comb(s[-1]-1,2))
def lines(t,p): # best t lines with p points
    if t==0: return 0 if p==0 else None
    if p<2*t: return None
    a,b=divmod(p,t);return (t-b)*comb(a,3)+b*comb(a+1,3)
bad=0
for n in range(3,26,2):
    t=n//2;R={};A={}
    for m in range(n+1,5*n+40):
        c=[]
        for v in range(4,m+1):
            l=lines(t-1,m-v)
            if l is not None: c.append(f(v)+l)
        k=lines(t-1,m-6);F=lines(t-1,m-7)
        re=min(c+([7+k] if k is not None else []));al=min([re]+([14+F] if F is not None else []))
        d,e=conj(n,m)-re,conj(n,m)-al
        x=1 if 2*n<=m and 2*m<=5*n-3 else 0
        y=x or (3 if 5*n-1<=2*m and m<=3*n-2 else 2 if m>=3*n-1 and 2*m<=7*n-7 else 0)
        bad+=(d!=x)+(e!=y)
        if d: R.setdefault(d,[]).append(m)
        if e: A.setdefault(e,[]).append(m)
    if n<=9: print(n,'real deficit',{k:(v[0],v[-1]) for k,v in R.items()},'all simple',{k:(v[0],v[-1]) for k,v in A.items()})
print('mismatches',bad)
assert bad==0

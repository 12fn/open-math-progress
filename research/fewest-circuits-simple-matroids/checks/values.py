"""The value table of the README. The printed configuration is built by dealing out vectors one at a time; the least value is taken over
all sums of one plane (or none) and lines, which by proof.md contain a minimiser. This is arithmetic, not a proof.
usage: values.py [altered]   (altered: the exception for the Fano plane is left out of the lower bound; must be rejected with exit code 3)"""
import sys
if not __debug__: sys.exit('refusing to run under -O: the checks are asserts')
from math import comb
if sys.argv[1:] not in ([],['altered']): sys.exit('usage: values.py [altered]')
def printed(n,m):
    if m==n: return 0
    t=n//2; k=[2]*t
    for i in range(m-n-n%2): k[i%t]+=1
    return sum(comb(x,3) for x in k)+(1+comb(k[-1]-1,2) if n%2 else 0)
def lines(t,p):
    """fewest circuits of t lines with p points together, each with at least 2"""
    if t==0: return 0 if p==0 else 10**9
    return 10**9 if p<2*t else (t-p%t)*comb(p//t,3)+p%t*comb(p//t+1,3)
def least(n,m,fano):
    t=n//2
    if n%2==0: return lines(t,m)
    if m==n: return 0
    c=min(comb(v-1,3)-v+4+lines(t-1,m-v) for v in range(4,m+1))
    c=min(c,7+lines(t-1,m-6)); return min(c,14+lines(t-1,m-7)) if fano else c
# bound of Theorem 2 with the best q
def bound(n,m,ex):
    T=lambda q:(ex.get(q,comb(q,3)-q+2) if n%2 and q>=2 else 0)
    return max(comb(q,2)*m-comb(q+1,3)*n+T(q) for q in range(1,m+1))
ex={4:1,5:4,6:14}
if sys.argv[1:]: del ex[5]
for n in range(2,26):
    for m in range(n,5*n+20):
        p,r,a=printed(n,m),least(n,m,False),least(n,m,True); odd=n%2 and n>1
        d=1 if odd and 2*n<=m and 2*m<=5*n-3 else 0; e=d or (3 if odd and 5*n-1<=2*m and m<=3*n-2 else 2 if odd and 3*n-1<=m and 2*m<=7*n-7 else 0)
        assert (r,a)==(p-d,p-e),(n,m,p,r,a)
        if m>n:
            if bound(n,m,ex)>a: print(f'REJECTED: the altered bound says at least {bound(n,m,ex)} circuits for rank {n}, {m} points, but {a} occur'); sys.exit(3)
            gap=1 if odd and 2*m==7*n-5 else 0      # here the inequality alone is one short; proof.md closes this size with Lemma 13
            assert bound(n,m,ex)==a-gap and bound(n,m,{4:1})==r
rows={3:[1,3,7,17,31,51,78,113,157],4:[1,2,5,8,14,20,30,40,55],5:[1,2,4,7,11,17,27,37,51],6:[1,2,3,6,9,12,18,24,30]}
for n,w in rows.items():
    got=[least(n,m,False) for m in range(n+1,n+10)]; assert got==w,(n,got)
    print(f'rank {n}, sizes {n+1} to {n+9}: least',*got,'; printed configuration',*[printed(n,m) for m in range(n+1,n+10)],'; all simple matroids',*[least(n,m,True) for m in range(n+1,n+10)])
print('ALL CHECKS PASSED')

# The ten-letter check behind Theorem 2, from the definitions. No packages.
import sys
from itertools import product
from fractions import Fraction as F
def least(w):
    n=len(w)
    for p in range(1,n+1):
        if all(w[i]==w[i+p] for i in range(n-p)): return p
def maxexp(w):
    return max(F(j-i,least(w[i:j])) for i in range(len(w)) for j in range(i+1,len(w)+1))
def strict(w): return maxexp(w)<F(7,3)
def ovf(w): return maxexp(w)<=2
W=[''.join(t) for t in product('01',repeat=10)]
L=[w for w in W if strict(w)]
print('7/3-free length 10:',len(L),'overlap-free',sum(map(ovf,L)),'others',[w for w in L if not ovf(w)])
bad=[(w,a) for w in L for a in '01' if strict(w[:5]+a+w[5:])]
print('legal central insertions into legal base:',bad)
bad2=[(w,a) for w in W for a in '01' if strict(w[:5]+a+w[5:])]
print('central insertions with legal output, base unrestricted:',len(bad2),bad2[:6])
def smallper(w): # factor of period p<=3 exponent>=7/3; overlap period<=3
    n=len(w); q=[p for p in (1,2,3) for i in range(n) if i+2*p+1<=n and all(w[j]==w[j+p] for j in range(i,i+p+1))]
    return min(q) if q else None
print('overlap periods after insertion', {smallper(w[:5]+a+w[5:]) for w in L for a in '01'})
print('example', strict('00101100'), strict('001001100'), maxexp('00101100'),maxexp('001001100'))
# is four attained at distance 4 from an end inside long words?
def ok_end(w):
    n=len(w)
    for p in range(1,n):
        l=-(-7*p//3)
        if l<=n and all(w[n-1-i]==w[n-1-i-p] for i in range(l-p)): return False
    return True
sys.setrecursionlimit(10000)
def ext(w,v,N):  # extend base w and output v by same letters
    if len(w)==N: return w
    for a in '01':
        if ok_end(w+a) and ok_end(v+a):
            r=ext(w+a,v+a,N)
            if r: return r
found=[]
for w in map(''.join,product('01',repeat=9)):
    if strict(w):
        for a in '01':
            v=w[:4]+a+w[4:]
            if strict(v): found.append((w,a,ext(w,v,300) is not None))
if len(L)!=48 or bad or not all(f[2] for f in found): sys.exit('CHECK FAILED')
print('gap 4 with >=5 on right:',len(found),'extendable to 300:',sum(f[2] for f in found))

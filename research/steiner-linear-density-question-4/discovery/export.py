"""Compress a numerical seed into an integer table for check.py."""
from fractions import Fraction as F
from itertools import product
import sys

t = F(sys.argv[2])
m = int(sys.argv[1])
k = m*5//17
r = m%k
s = abs(t)
ratio = (1-3*s)*(k-r)/(r*(4*s-1))
a,b = ratio.as_integer_ratio()
scale = 10**17
floor = scale//10**6
with open('test'+sys.argv[1]+sys.argv[2]) as f:
    w = [round(F(v)*scale) for v in f]
if t < 0:
    from check import legal
    scale,floor = 1,0
    top = max(map(abs,w))
    w = [u*10**10//top for u in w]
    hi = max(w[i*m+j]+w[i*m+l]+w[j*m+l] for i,j,l in product(range(m),repeat=3) if legal(i,j,l,k))
    w = [(hi+2)//3 - x for x in w]
with open(sys.argv[3], 'w') as f:
    print(m,k,a,b,scale,floor,file=f)
    for i in range(0,len(w),m):
        print(*w[i:i+m],file=f)

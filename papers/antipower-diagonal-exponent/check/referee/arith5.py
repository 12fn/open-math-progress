# The count at the end of the step "Lengths served by one pair" (Section 5) as pure arithmetic:
# all pairs (b,j) with A <= jb < A+g and jb = a mod p, for small L and all p, a and many A, against 2J/f + 4g/p.
from math import gcd
from collections import defaultdict
bad=0;tot=0;worst=0
for L in (32,40,48,64,72):
  g=L//8
  for p in range(1,L//4+1):
    for A in range(L,8*L+1,3):
      byres=defaultdict(lambda: defaultdict(set))
      for b in range(L+g+1,L+2*g+1):
        d=gcd(b,p)
        for j in range(1,A//(L+g)+3):
          if A<=j*b<A+g: byres[j*b%p][d].add(b); assert A/L/2<=j<=2*A/L
      for a,D in byres.items():
        for d,S in D.items():
          assert a%d==0
          H=gcd(a//d,p//d); bd=2*A/L/H+4*g/p; tot+=1; worst=max(worst,len(S)/bd)
          if len(S)>bd+1e-9: bad+=1
print('classes',tot,'bad',bad,'worst',worst)

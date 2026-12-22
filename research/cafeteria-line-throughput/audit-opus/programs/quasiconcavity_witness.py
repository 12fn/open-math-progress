"""Exact failure of quasi-concavity at four stations (own stop chain, exact linear solve)."""
from fractions import Fraction as F
from exact_rate import lam
P=[(1,750,1,48),(13,749,13,25),(25,748,25,2)]
L=[lam([F(x,800) for x in p]) for p in P]
assert all(a+c==2*b for a,b,c in zip(*P)) and L[1]<min(L[0],L[2])
assert L==[F(54464000000000000,51091919681889073),F(429278625792000000,402729720221200337),F(26841448448000000,25179512265902417)]
print(*L,[float(x) for x in L])

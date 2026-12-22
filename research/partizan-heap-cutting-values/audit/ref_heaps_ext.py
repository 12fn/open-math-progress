# Referee extension: odd cuts below 2k are harmless; only the least EVEN cut of Right matters (1 in Right's list).
from ref_heaps import *
import itertools
bad=0;t=0
for mask in range(256):
    rc={1}|{c for i,c in enumerate(range(2,10)) if mask>>i&1}; ev=[c for c in rc if c%2==0]
    C=heaps({1},rc,40)
    for n in range(1,41):
        t+=1; want=claimed(n,min(ev)) if ev else (Z if n%2 else STAR)
        bad+=C[n]!=want
print("all 256 Right lists {1} u S, S in 2..9, n<=40: heaps",t,"mismatches",bad)

"""Exact checker for Proposition 3.2 of proof.md (M=6,7,8): every member of the chain C_M, and 1^M when N>M, is the strict
unique optimum at some rational point, so every set O_M must contain it.  Standard library only.
usage: check_forced.py certificates/forced.json"""
import sys, json
from fractions import Fraction as Q
from check_all_M import partitions, correct
CHAINS={6:"6,51,42,321,2211,21111",7:"7,61,52,43,421,331,322,3211,2221,22111,211111",8:"8,71,62,53,431,422,332,3221,32111,22211,221111,2111111"}
data=json.load(open(sys.argv[1])); ok=True
for M,s in CHAINS.items():
    want={tuple(map(int,x)) for x in s.split(",")}|{(1,)*M}; P=list(partitions(M,M)); got=set()
    for r in data:
        if r["M"]!=M: continue
        f,d,v=Q(r["PF"]),Q(r["PD"]),tuple(r["best"])
        if not(0<=f<d<=1 and v in P): ok=False; continue
        a=correct(v,f,d,True)                       # N>M: every placement leaves a site empty
        if all(a>correct(w,f,d,True) for w in P if w!=v): got.add(v)
    good=got==want; ok&=good
    print(f"M={M}: {len(got)} of {len(want)} placements shown to be forced")
print("VERIFIED" if ok else "REJECTED"); sys.exit(not ok)

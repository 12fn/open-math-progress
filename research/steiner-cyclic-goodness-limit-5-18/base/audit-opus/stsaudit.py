# Independent audit (Opus) of STS(21) cyclic goodness claims.
from itertools import combinations
n=21
def windows(m): return [frozenset((s+i)%n for i in range(m)) for s in range(n)]
def in_window(B,m): return any(set(B)<=W for W in windows(m))
# 1. witness
st=[(0,1,10),(0,2,6),(0,3,8),(0,7,14)]
blocks={frozenset((x+i)%n for x in B) for B in st for i in range(n)}
print("blocks",len(blocks))
pc={}
for B in blocks:
    for p in combinations(sorted(B),2): pc[p]=pc.get(p,0)+1
assert len(pc)==210 and set(pc.values())=={1}, "not STS"
print("STS(21) OK: 70 blocks, every pair exactly once")
print("max m with natural order cyclically m-good:", max(m for m in range(3,22) if not any(in_window(B,m) for B in blocks)))
# 2. weight certificate: brute force over ALL 1330 triples
w=[None,-8,-7,-5,-3,-1,1,8,6,4,4]
dist=lambda a,b: min((a-b)%n,(b-a)%n)
assert sum(w[dist(a,b)] for a,b in combinations(range(n),2))==-21
legal=[T for T in combinations(range(n),3) if not in_window(T,7)]
mn=min(sum(w[dist(a,b)] for a,b in combinations(T,2)) for T in legal)
print("legal (7-window-free) triples:",len(legal),"min weight",mn)
assert mn>=0
# 3. LP-duality sanity: total over any STS of 7-free blocks = -21 <0 but each >=0 -> contradiction.
# 4. independent exhaustive confirmation by exact cover: search for STS(21) using only legal triples (natural order WLOG).
import sys
legal_set=[frozenset(T) for T in legal]
bypair={}
for T in legal_set:
    for p in combinations(sorted(T),2): bypair.setdefault(p,[]).append(T)
print("pairs with no legal triple:",[p for p in combinations(range(n),2) if p not in bypair])

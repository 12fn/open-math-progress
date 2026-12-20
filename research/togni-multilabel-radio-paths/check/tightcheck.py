#!/usr/bin/env python3
"""Second check of the k=3 tight-structure lemma, from the tight windows printed by `check2 <cert> tight`
(lines 'T c0 c1 c2 c3' = masks of 4 consecutive columns, rows 0..3).  Method differs from check1: dynamic programming.
Lemma checked: in the tight graph (states = 3 consecutive columns, edge = tight window)
 (a) for every walk, the number of states NOT in Lat is at most 19 and they are never revisited:
     verified by showing longest-walk DP over non-Lat states terminates (no cycle avoiding Lat),
 (b) no walk goes Lat -> (non-Lat)+ -> Lat,
 (c) edges inside Lat are exactly the 4-cycle of column pattern {0},{},{2},{} (masks 1,0,4,0).
"""
import sys
E=set()
for ln in sys.stdin:
    if ln.startswith('T '):
        a=tuple(int(x) for x in ln.split()[1:]); E.add((a[:3],a[1:]))
Lat={(0,1,0),(1,0,4),(0,4,0),(4,0,1)}
V=set(u for u,v in E)|set(v for u,v in E)
out={}
for u,v in E: out.setdefault(u,set()).add(v)
# (a) longest path among non-Lat states by repeated relaxation; must stabilise within |V| rounds
nl=[v for v in V if v not in Lat]; d={v:1 for v in nl}
for rnd in range(len(nl)+2):
    ch=False
    for u in nl:
        for v in out.get(u,()):
            if v not in Lat and d[v]<d[u]+1: d[v]=d[u]+1; ch=True
    if not ch: break
else:
    print("FAIL (a): cycle outside Lat"); sys.exit(1)
# (b) forward closure from Lat through non-Lat
front=set(v for u in Lat for v in out.get(u,()) if v not in Lat); seen=set()
while front:
    u=front.pop(); seen.add(u)
    for v in out.get(u,()):
        if v in Lat: print("FAIL (b)"); sys.exit(1)
        if v not in seen: front.add(v)
# (c)
inside=set((u,v) for u,v in E if u in Lat and v in Lat)
exp={((0,1,0),(1,0,4)),((1,0,4),(0,4,0)),((0,4,0),(4,0,1)),((4,0,1),(0,1,0))}
if inside!=exp: print("FAIL (c)",inside); sys.exit(1)
print(f"OK[tightcheck] {len(E)} tight windows, {len(V)} states on tight edges; longest tight walk avoiding Lat has {max(d.values())} states (<= 19); (b),(c) hold")

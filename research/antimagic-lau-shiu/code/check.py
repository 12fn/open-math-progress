#!/usr/bin/env python3
"""Independent checker (no solver imports). Usage: check.py labelling.json
JSON: {"a":..,"b":..,"m":..,"labels":{"c,u,i,v,i":L, "c,u,i,x,j":L, "c,v,i,x,j":L}}
Builds a(bP2 v O_m) from the definition in Lau-Shiu (vertices u_i,v_i,x_j per copy; edges u_iv_i,u_ix_j,v_ix_j),
checks: labels are a bijection E -> {1..|E|}; adjacent vertices have different sums; reports #distinct sums."""
import json, sys
d = json.load(open(sys.argv[1])); a, b, m = d["a"], d["b"], d["m"]
E = []
for c in range(a):
    for i in range(b):
        E.append(((c,'u',i),(c,'v',i)))
        for j in range(m):
            E.append(((c,'u',i),(c,'x',j))); E.append(((c,'v',i),(c,'x',j)))
def key(e): return ",".join(str(t) for v in e for t in v)
lab = {e: d["labels"][key(e)] for e in E}
assert len(d["labels"]) == len(E) == a*b*(2*m+1)
assert sorted(lab.values()) == list(range(1, len(E)+1)), "not a bijection onto 1..q"
s = {}
for (p, r), L in lab.items():
    s[p] = s.get(p, 0) + L; s[r] = s.get(r, 0) + L
assert len(s) == a*(2*b+m)
for (p, r) in E: assert s[p] != s[r], "adjacent equal sums"
print(f"OK a={a} b={b} m={m} q={len(E)} local antimagic; distinct vertex sums = {sorted(set(s.values()))} (count {len(set(s.values()))})")

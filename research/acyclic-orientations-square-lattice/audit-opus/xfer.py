# Independent referee transfer for a0 of P_w x P_L via deletion-contraction (T(G,1,0)).
import sys
from collections import defaultdict

def canon(p):
    m = {}; out = []
    for x in p:
        if x not in m: m[x] = len(m)
        out.append(m[x])
    return tuple(out)

def horiz(vec, w):
    # process horizontal edges (k,k+1) of current row, k=0..w-2
    for k in range(w-1):
        nv = defaultdict(int)
        for p, c in vec.items():
            a, b = p[k], p[k+1]
            if a == b: continue            # loop -> A=0
            nv[p] += c                      # delete
            q = tuple(a if x == b else x for x in p)
            nv[canon(q)] += c               # contract
        vec = nv
    return vec

def vert(vec, w):
    # new row; vertical edges col by col, new site replaces old one
    for k in range(w):
        nv = defaultdict(int)
        for p, c in vec.items():
            # contract: new site joins old site's block (same tuple)
            nv[p] += c
            # delete: old site forgotten (stranded if its block had no other member), new site fresh singleton
            if p.count(p[k]) == 1: continue
            q = list(p); q[k] = -1
            nv[canon(q)] += c
        vec = nv
    # drop states with adjacent equal sites (pending horizontal loop)
    return {p: c for p, c in vec.items() if all(p[i] != p[i+1] for i in range(w-1))}

def T(vec, w): return vert(horiz(vec, w), w)

def F(w, L):
    vec = {tuple(range(w)): 1}
    for _ in range(L-1): vec = T(vec, w)
    vec = horiz(vec, w)
    return vec.get(tuple([0]*w), 0)

if __name__ == "__main__":
    for w, L in [(2,2),(2,3),(3,3),(3,4),(4,3),(2,6),(3,5),(5,3),(4,4)]:
        print(w, L, F(w, L))

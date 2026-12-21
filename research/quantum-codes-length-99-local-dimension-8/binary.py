"""Independent audit by conversion to ordinary binary Pauli checks.

No imports from search.py or check.py. Use --matrix for 48 rows of 99 blocks,
each block printed X0 X1 X2 Z0 Z1 Z2, and five logical labels in the same order.
"""
import sys
from functools import reduce
from operator import xor
from pathlib import Path


def verify(flag, explanation):
    if not flag:
        raise ValueError(explanation)


# Power/log tables using T^(s+7) = T^(s+1)+T^s, with a period check.
exp = [2**i for i in range(7)]
for s in range(127):
    exp.append(exp[s+1] ^ exp[s])
verify(exp[127:] == exp[:7] and sorted(exp[:127]) == list(range(1,128)), "period")
log = {exp[i]: i for i in range(127)}


def times(*factors):
    if 0 in factors:
        return 0
    return exp[sum(log[f] for f in factors) % 127]


def raised(v, n):
    if n == 0:
        return 1
    return 0 if v == 0 else exp[(log[v]*n) % 127]


def trace(v):
    return reduce(xor, (raised(v, 2**i) for i in range(7)))


# In particular Tr(v) is the low bit in this polynomial basis.
verify(all(trace(v) == v % 2 for v in range(128)), "trace")


def coordinates(a, b):
    """Symplectic Gram-Schmidt for the quotient, retaining actual field lifts."""
    adj = []
    for u in range(128):
        adj.append(times(a,u,u) ^ times(b,u,u,u,u)
                   ^ raised(times(a,u),64) ^ raised(times(b,u),32))
    verify([i for i,v in enumerate(adj) if not v] == [0,1], "radical")

    def bracket(u, v):
        return times(adj[u],v) & 1

    base = [2,4,8,16,32,64]
    X, Z = [], []
    while base:
        x = base.pop(0)
        z = next((v for v in base if bracket(x,v)), None)
        verify(z is not None, "singular")
        X.append(x)
        Z.append(z)
        base.remove(z)
        base = [v ^ (bracket(x,v)*z) ^ (bracket(z,v)*x) for v in base]
    out = [sum(bracket(v,q) << j for j,q in enumerate(Z+X)) for v in range(128)]
    for v in range(128):
        verify(reduce(xor, (q for j,q in enumerate(X+Z) if out[v] >> j & 1), 0)
               ^ v in (0,1), "lift mismatch")
    for j,p in enumerate(X+Z):
        for k,q in enumerate(X+Z):
            verify(bracket(p,q) == (abs(k-j) == 3), "frame")
    return out


mask = sum(7 << (6*i) for i in range(99))


def symp(w, v):
    swap = ((v & mask) << 3) | ((v >> 3) & mask)
    return (w & swap).bit_count() % 2


def rank(rows):
    # Row reduction at the least set bit.
    rows = list(rows)
    d = 0
    for col in range(594):
        pick = next((i for i in range(d,len(rows)) if rows[i] & (1<<col)), None)
        if pick is not None:
            rows[d],rows[pick] = rows[pick],rows[d]
            for j in range(d+1,len(rows)):
                if rows[j] & (1<<col):
                    rows[j] ^= rows[d]
            d += 1
    return d


def audit(orbit_text, word_text, matrix=False, quiet=False):
    points = []
    rows = [0]*48
    words = [0]*5
    supplied = [list(map(int,line.split())) for line in word_text.splitlines()]
    verify(len(supplied) == 5, "word count")
    for r,values in enumerate(supplied,3):
        verify(values[0] == r and len(values)==r+2, "word shape")
        verify(all(v in range(2,128,2) for v in values[1:]), "word support")
    seeds = orbit_text.splitlines()
    verify(len(seeds)==15, "seeds")
    for i,line in enumerate(seeds):
        p,c,d = map(int,line.split())
        verify(all(0<=z<128 for z in (p,c,d)), "seed format")
        verify((p==0 and c<=1 and d<=1) if i==0 else p>1, "orbit type")
        for j in range(1 if i==0 else 7):
            x,a,b = (raised(z,1<<j) for z in (p,c,d))
            shift = 6*len(points)
            cv = coordinates(a,b)
            for idx in range(48):
                degree,bit = divmod(idx+1,7)
                v = times(raised(x,degree),2**bit)
                rows[idx] |= cv[v] << shift
            for h,values in enumerate(supplied):
                if len(points)+1 < len(values):
                    words[h] |= cv[values[len(points)+1]] << shift
            points.append((x,a,b))
    verify(len({x for x,a,b in points})==99, "collision")
    for idx,lim in [(1,19),(2,31)]:
        for j in range(lim):
            verify(reduce(xor,(times(site[idx],raised(site[0],j)) for site in points))==0,
                   "moment mismatch")
    verify(all(symp(u,v)==0 for u in rows for v in rows), "Gram matrix")
    for i,(m,k,d) in enumerate([(21,92,4),(27,90,5),(36,87,6),(42,85,7),(48,83,8)]):
        w = words[i]
        verify(3*(99-k)==m and 7*(d-1)-1<=m and k+2*d>=99, "parameters")
        verify(rank(row >> (6*d) for row in rows[:m])==m, "complement rank")
        verify(rank(row % (1<<(6*d)) for row in rows[:m])==6*d-(6 if d==8 else 3),
               "restricted rank")
        verify(sum(bool((w >> (6*j)) & 63) for j in range(99))==d, "weight")
        verify(not any(symp(row,w) for row in rows[:m]), "logical syndrome")
        verify(rank(rows[:m]+[w])==m+1, "logical in stabilizer")
        if not (quiet or matrix):
            print(f"PASS  k={k}  rank={m}  logical weight={d}  augmented rank={m+1}")
    if matrix:
        for w in rows+words:
            print(" ".join(format(w >> (6*i) & 63,"06b")[::-1] for i in range(99)))


if __name__=="__main__":
    args = [s for s in sys.argv[1:] if s!="--matrix"]
    audit(Path(args[0] if args else "orbits.txt").read_text(),
          Path(args[1] if len(args)>1 else "words.txt").read_text(),
          matrix="--matrix" in sys.argv)

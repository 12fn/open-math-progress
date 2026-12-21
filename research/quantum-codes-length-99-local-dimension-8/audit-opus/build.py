"""Independent referee construction of the claimed length-99 stabilizers.
Own GF(128) arithmetic (exp/log tables), reads only the data files orbits.txt and words.txt."""
import sys, itertools, random

MOD = (1 << 7) | (1 << 1) | 1  # T^7+T+1
def mulslow(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x80:
            a ^= MOD
    return r
# find primitive element and build log tables
for g in range(2, 128):
    seen, x = set(), 1
    for _ in range(127):
        seen.add(x); x = mulslow(x, g)
    if len(seen) == 127:
        break
EXP = [0] * 254; LOG = [None] * 128
x = 1
for i in range(127):
    EXP[i] = EXP[i + 127] = x; LOG[x] = i; x = mulslow(x, g)
def mul(a, b):
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]
def pw(a, e):
    if e == 0: return 1
    return 0 if a == 0 else EXP[(LOG[a] * e) % 127]
# sanity: table mult == slow mult on all pairs
assert all(mul(a, b) == mulslow(a, b) for a in range(128) for b in range(128))
def tr(z):
    s, y = 0, z
    for _ in range(7):
        s ^= y; y = mul(y, y)
    assert s in (0, 1)
    return s
TR = [tr(z) for z in range(128)]
assert TR[1] == 1

def B(a, b, v, w):
    return TR[mul(a, mul(v, mul(w, w)) ^ mul(mul(v, v), w)) ^ mul(b, mul(v, pw(w, 4)) ^ mul(pw(v, 4), w))]

seeds = [tuple(map(int, l.split())) for l in open("../orbits.txt").read().split("\n") if l.strip()]
D = []
for (x, a, b) in seeds:
    cnt = 1 if x == 0 else 7
    for _ in range(cnt):
        D.append((x, a, b)); x, a, b = mul(x, x), mul(a, a), mul(b, b)
assert len(D) == 99 and len({d[0] for d in D}) == 99, "sites"
# orbit closure (needed for Frobenius symmetry)
for o in range(14):
    blk = D[1 + 7 * o: 8 + 7 * o]
    x, a, b = blk[-1]
    assert (mul(x, x), mul(a, a), mul(b, b)) == blk[0]
# each local form: radical exactly {0,1}; nondegenerate on quotient basis T^1..T^6
QB = [1 << i for i in range(1, 7)]
def rank2(vecs):
    vecs = [v for v in vecs]; r = 0
    piv = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h]
            else: piv[h] = v; r += 1; break
    return r
for (x, a, b) in D:
    rad = [v for v in range(128) if all(B(a, b, v, w) == 0 for w in range(128))]
    assert rad == [0, 1], rad
    # alternating
    assert all(B(a, b, v, v) == 0 for v in range(128))
    G = [sum(B(a, b, QB[i], QB[j]) << j for j in range(6)) for i in range(6)]
    assert rank2(G) == 6
# checks: monomials u*X^j, ordered by j then bit of u, omitting (0, u=1)
mons = [(j, 1 << i) for j in range(7) for i in range(7) if (j, i) != (0, 0)]
assert len(mons) == 48
labels = [[mul(u, pw(x, j)) for (x, a, b) in D] for (j, u) in mons]  # row -> site -> label in K
# commutation of all 48 rows
bad = 0
for p in range(48):
    for q in range(p + 1, 48):
        s = 0
        for t, (x, a, b) in enumerate(D):
            s ^= B(a, b, labels[p][t], labels[q][t])
        bad += s
assert bad == 0, "non-commuting pairs"
print("all 1128 pairs commute; local radicals {0,1}; forms nondegenerate on K/F2")
# labels mod F2 as 6 bits (coords on T^1..T^6) ; row independence
lab6 = [sum(((labels[p][t] >> 1) & 63) << (6 * t) for t in range(99)) for p in range(48)]
for m in (21, 27, 36, 42, 48):
    assert rank2(lab6[:m]) == m, m
print("ranks of prefixes 21,27,36,42,48 full")
# Frobenius invariance of row spaces (for m=42 and 48; also report m=36)
perm = [0] + [1 + 7 * (o) + ((p + 1) % 7) for o in range(14) for p in range(7)]  # site t -> sigma(t)
def phi(row):
    out = [0] * 99
    for t in range(99):
        out[perm[t]] = mul(row[t], row[t])
    return sum(((out[t] >> 1) & 63) << (6 * t) for t in range(99))
for m in (21, 27, 36, 42, 48):
    base = rank2(lab6[:m])
    inv = all(rank2(lab6[:m] + [phi(labels[p])]) == base for p in range(m))
    print(f"m={m}: Frobenius-invariant row space: {inv}")
# symplectic form preserved by phi on each site
for t, (x, a, b) in enumerate(D):
    x2, a2, b2 = D[perm[t]]
    assert x2 == mul(x, x) and a2 == mul(a, a) and b2 == mul(b, b)
    for v in QB:
        for w in QB:
            assert B(a, b, v, w) == B(a2, b2, mul(v, v), mul(w, w))
print("phi preserves the total symplectic form")
# pairing columns: site t, basis e_i: column bit p = B_x(e_i, label_p)
with open("cols.txt", "w") as fh:
    for t, (x, a, b) in enumerate(D):
        cols = [sum(B(a, b, e, labels[p][t]) << p for p in range(48)) for e in QB]
        fh.write(" ".join(map(str, cols)) + "\n")
# logical words: claimed words in C^perp of weight d, not in C (C has min wt >= 9 proven by rank below)
words = [list(map(int, l.split())) for l in open("../words.txt").read().split("\n") if l.strip()]
for wrow, m in zip(words, (21, 27, 36, 42, 48)):
    r = wrow[0]; vals = wrow[1:]
    assert len(vals) == r + 1 and all(v not in (0, 1) for v in vals)
    ok = all(sum(B(D[t][1], D[t][2], vals[t], labels[p][t]) for t in range(r + 1)) % 2 == 0 for p in range(m))
    print(f"word r={r}: weight {r+1}, commutes with all {m} checks: {ok}")
    wv = sum(((vals[t] >> 1) & 63) << (6 * t) for t in range(r + 1))
    print(f"   word outside stabilizer row space: {rank2(lab6[:m] + [wv]) == m + 1}")

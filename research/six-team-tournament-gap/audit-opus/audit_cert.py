"""Audit reader, unbounded Python integers. Shares no code with check.cpp or sharp.py.
usage: audit_cert.py <author dir> orb0.txt paper.txt canonwords.txt libout.txt
orb0.txt / paper.txt come from recount.cpp; canonwords.txt = recount canon applied to the row words."""
import sys, gzip, itertools as it, collections
from fractions import Fraction as F
A, orb, pap, can, libout = sys.argv[1:]
ED = list(it.combinations(range(6), 2)); ix = {}
for e, (i, j) in enumerate(ED): ix[i, j] = ix[j, i] = e
PE = [[ix[p[i], p[j]] for i, j in ED] for p in it.permutations(range(6))]
S7 = ["14,18,20,18,14","16,16,20,18,14","14,16,22,18,14","14,16,20,22,14","14,18,20,16,16","14,18,22,16,14","14,22,20,16,14"]
def legal(t):
    prev = {}
    for i in range(6):
        aw = [x for x in t[i] if x != i]; assert sorted(aw) == [x for x in range(6) if x != i]
        for r in range(7): assert 0 < sum(x == i for x in t[i][r:r+4]) < 4
    for r in range(10):
        opp = {}
        for i in range(6):
            if t[i][r] != i:
                j = t[i][r]; assert t[j][r] == j and i not in opp and j not in opp; opp[i] = j; opp[j] = i
        assert len(opp) == 6 and all(opp[i] != prev.get(i) for i in opp); prev = opp
def vec(t):
    v = [0]*15
    for i in range(6):
        p = [i] + t[i] + [i]
        for x, y in zip(p, p[1:]):
            if x != y: v[ix[x, y]] += 1
    return tuple(v)
# --- Theorem 2 of the paper, from the unsymmetrised search
sched = []
for l in open(pap):
    c, *t, w = l.split(); t = [list(map(int, s)) for s in t]; legal(t); v = vec(t); assert ''.join(map(str, v)) == w
    cuts = [sum(v[e] for e, (i, j) in enumerate(ED) if i <= k < j) for k in range(5)]
    assert ','.join(map(str, cuts)) == c
    sched.append((c, t, v))
first = [(c, t, v) for c, t, v in sched if t[0].index(1) < t[1].index(0)]   # first 1-2 game at home of t2
cnt = collections.Counter(c for c, _, _ in first)
print('all fixed-order optimal schedules', len(sched), '; with first t1-t2 game at t2:', len(first), [cnt[s] for s in S7])
selfpair = 0
for c, t, v in first:
    u = [[5 - x for x in reversed(t[5 - i])] for i in range(6)]; selfpair += u == t
print('schedules with S = Phi(Psi(S)):', selfpair)
base = {v for _, _, v in first}; full = {v for _, _, v in sched}; assert base == full
lib = {tuple(v[e] for e in p) for v in base for p in PE}
print('distinct vectors of the 295:', len(base), '; closure under 720 relabelings:', len(lib))
def lo(v, D): return min(sum(D[a]*b for a, b in zip([0]*0 or p, v)) for p in PE)
CON = [1]*15; CON[0] = CON[14] = 2
best = [min(sum(CON[e]*x for e, x in zip(p, v)) for p in PE) for _, _, v in first]
print('JAIR instance: library min', min(best), 'reached by', best.count(min(best)), 'of the 295')
# --- certificate
D = list(map(int, open(A + '/witness.txt').readline().split()))
W = [list(map(int, l.strip())) for l in open(A + '/witness.txt').read().splitlines()[1:]]
legal(W); w0 = vec(W); dist = lambda i, j: 0 if i == j else D[ix[i, j]]
tri = [(i, j, k) for i, j in ED for k in range(6) if k not in (i, j)]
assert all(dist(i, j) <= dist(i, k) + dist(k, j) for i, j, k in tri) and min(D) > 0
print('witness legal, vector', ''.join(map(str, w0)), 'travel', sum(a*b for a, b in zip(w0, D)),
      'degenerate triangles', [t for t in tri if dist(t[0], t[1]) == dist(t[0], t[2]) + dist(t[2], t[1])])
vals = [sum(a*b for a, b in zip(v, D)) for v in lib]; print('library min on witness', min(vals), 'by', vals.count(min(vals)), 'vectors')
best = [min(sum(D[e]*x for e, x in zip(p, v)) for p in PE) for _, _, v in first]
print('   reached by', best.count(1616), 'of the 295 templates')
f = gzip.open(A + '/packing.txt.gz', 'rt'); dic = f.readline().split()
cols = [None]*15
for i, j, k in tri:
    c = [0]*15; c[ix[i, j]] -= 1; c[ix[i, k]] += 1; c[ix[k, j]] += 1; cols.append((0, c))
assert len(cols) == 75
for s in dic: cols.append((1, list(map(int, s))))
assert len(set(dic)) == len(dic) and {tuple(c) for b, c in cols[75:]} == lib; print('dictionary equals my library:', len(dic))
open(libout, 'w').write('\n'.join(''.join(map(str, v)) for v in sorted(lib)) + '\n')
mine = {l.split()[0] for l in open(orb)}; seen = set(); tight = []; n = 0; worst2 = F(0)
canon = open(can)
for l in f:
    w, d, m, *r = l.split(); d, m = int(d), int(m); r = list(map(int, r)); assert d > 0 and len(r) == 2*m and len(w) == 15
    tot = [0]*15; y = 0
    for k, a in zip(r[::2], r[1::2]):
        assert a > 0 and k >= 15; b, c = cols[k]; y += a*b
        for e in range(15): tot[e] += a*c[e]
    assert all(t <= d*int(x) for t, x in zip(tot, w)), w
    assert 202*y >= 193*d, w
    if 202*y == 193*d: tight.append((w, d, y, r))
    c = canon.readline().strip(); assert c in mine and c not in seen; seen.add(c); n += 1
assert seen == mine; print('rows', n, 'all valid; row orbits equal my orbit set; tight rows', len(tight))
(w, d, y, r), = tight; assert w == ''.join(map(str, w0))
M = [list(map(F, cols[k][1])) + [F(cols[k][0])] for k in r[::2]]; det = F(1)
for j in range(15):
    p = next(i for i in range(j, 15) if M[i][j]); M[j], M[p] = M[p], M[j]; det *= M[j][j] * (-1 if p != j else 1)
    M[j] = [x / M[j][j] for x in M[j]]
    for i in range(15):
        if i != j and M[i][j]: M[i] = [x - M[i][j]*z for x, z in zip(M[i], M[j])]
print('tight d,y', d, y, 'det', det, 'unique solution times 1616:', [str(x[15]*1616) for x in M])
print('stabiliser of w0:', sum(all(w0[p[e]] == w0[e] for e in range(15)) for p in PE), ' of D0:', sum(all(D[p[e]] == D[e] for e in range(15)) for p in PE))

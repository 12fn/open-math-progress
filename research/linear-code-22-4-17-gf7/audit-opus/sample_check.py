# Independent random-sample replay of cert/cover matrices and cert/lift thresholds (written from proof.md only).
import random, sys, itertools
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 12345)
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 300
D = sys.argv[3] if len(sys.argv) > 3 else '../cert'
lines = open(D + '/cover').read().split('\n')
nr, nw = map(int, lines[0].split())
reps = lines[1:1 + nr]
rows = [l.split() for l in lines[1 + nr:1 + nr + nw]]
lift = open(D + '/lift').read().split()
inv = [0, 1, 4, 5, 2, 3, 6]

def parse(w):
    g = w.split('.'); assert len(g) == 8
    return [sorted(int(c) for c in s) for s in g]

def dirvec(t): return (1, t) if t < 7 else (0, 1)

def pts(w):
    P = {(0, 0, 1)}
    for t, H in enumerate(parse(w)):
        for h in H: P.add(dirvec(t) + (h,))
    return P

def norm(p):
    for c in p:
        if c % 7:
            i = inv[c % 7]; return tuple(x * i % 7 for x in p)
    raise ValueError('zero')

def det3(M):
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
            + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])) % 7

# cover sample
bad = 0
idx = random.sample(range(nw), min(NS * 10, nw))
for i in idx:
    w, r, m = rows[i]
    M = [[int(m[3*a+b]) for b in range(3)] for a in range(3)]
    assert det3(M) != 0
    R = pts(reps[int(r)])
    img = {norm(tuple(sum(M[a][b]*p[b] for b in range(3)) % 7 for a in range(3))) for p in R}
    if img != pts(w): bad += 1
print('cover sample:', len(idx), 'rows checked, bad =', bad)

# lift sample
shape = lambda w: ''.join(str(len(H)) for H in parse(w))
byshape = {}
for w, r, m in rows: byshape.setdefault(shape(w), []).append(w)

def local_bijections(t, Y, X):
    out = []
    for perm in itertools.permutations(X):
        if t == 0 and (perm[0] != 0 or perm[1] != 1): continue
        if t == 7 and len(perm) and perm[0] != 0: continue
        if len(Y) == 3:
            (y0, y1, y2), (x0, x1, x2) = Y, perm
            if ((x2-x0)*(y1-y0) - (x1-x0)*(y2-y0)) % 7 == 0: continue
        out.append(list(zip(Y, perm)))
    return out

def E(k, Yw, Xw):
    Y, X = parse(Yw), parse(Xw)
    locs = [local_bijections(t, Y[t], X[t]) for t in range(8)]
    cnt = {}
    def planes(t, y, x):
        U, V = dirvec(t)
        for s in range(1, k + 1):
            for A in range(7):
                for B in range(7):
                    if (A*U + B*V + s*y - x) % 7 == 0: yield (s, A, B)
    def rec(t):
        if t == 8: return True
        for L in locs[t]:
            added = []; ok = True
            for (y, x) in L:
                for pl in planes(t, y, x):
                    cnt[pl] = cnt.get(pl, 0) + 1; added.append(pl)
                    if cnt[pl] > 5: ok = False
            if ok and rec(t + 1):
                for pl in added: cnt[pl] -= 1
                return True
            for pl in added: cnt[pl] -= 1
        return False
    return rec(0)

pairs = [(r, j) for r in range(nr) for j in range(len(lift[r]))]
sample = random.sample(pairs, NS)
# also every pair with the largest observed threshold
sample += [(r, j) for r in range(nr) for j, c in enumerate(lift[r]) if c >= '4']
bad = 0
from collections import Counter
seen = Counter()
for r, j in sample:
    Yw = reps[r]; Xw = byshape[shape(Yw)][j]; k = int(lift[r][j]); seen[k] += 1
    if E(k, Yw, Xw) or (k > 0 and not E(k - 1, Yw, Xw)):
        bad += 1; print('BAD', r, j, k)
print('lift sample:', len(sample), 'pairs, threshold distribution', dict(sorted(seen.items())), 'bad =', bad)
assert len(lift) == nr and all(len(lift[r]) == len(byshape[shape(reps[r])]) for r in range(nr))
print('lift lengths match shape catalogue sizes')

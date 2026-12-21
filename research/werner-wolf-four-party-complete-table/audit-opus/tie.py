"""Five-slot form check: (i) max|F_N| over 5 real unit vectors (alternating maximisation) vs
the torus value; (ii) which original orbits are joined by permuting the 5 slots."""
import itertools, json, sys
import numpy as np
sys.argv = ['x', 'orbits']
import ww_audit as W
reps = W.orbits()
G = W.gens()
# map every word to its orbit minimum
omin = {}
for r, _, _ in reps:
    orb = {r}; fr = [r]
    while fr:
        a = fr.pop()
        for g in G:
            b = g(a)
            if b not in orb: orb.add(b); fr.append(b)
    for b in orb: omin[b] = r
E = [x for x in range(32) if bin(x).count('1') % 2 == 0]
def C(N):
    return {x: (-1) ** (bin(x).count('1') // 2) * (-1) ** ((N >> (x & 15)) & 1) for x in E}
def word_of(Cd):
    # back to f on 4 bits: f(u) = C(x)*(-1)^{|x|/2}, x the even lift of u
    g = 0
    for x, c in Cd.items():
        f = c * (-1) ** (bin(x).count('1') // 2)
        if f == -1: g |= 1 << (x & 15)
    return g
def enlarged(N):
    Cd = C(N); out = set()
    for p in itertools.permutations(range(5)):
        def mp(x): return sum(((x >> p[i]) & 1) << i for i in range(5))
        out.add(omin[word_of({x: Cd[mp(x)] for x in E})])
    return sorted(out)
fam = {}
for N in W.ROWS:
    fam.setdefault(tuple(enlarged(N)), []).append(N)
print('number of 5-slot families', len(fam))
for k in fam: print(' family', list(k))
for a, b in [(7, 22), (280, 319), (287, 360)]:
    print('tie', a, b, 'same family:', b in enlarged(a))
# five-vector alternating maximisation
def F5(N, rng, iters=300, starts=40):
    Cd = C(N); best = 0
    for _ in range(starts):
        V = rng.normal(size=(5, 2)); V /= np.linalg.norm(V, axis=1, keepdims=True)
        for it in range(iters):
            j = it % 5
            coef = np.zeros(2)
            for x, c in Cd.items():
                pr = c
                for i in range(5):
                    if i != j: pr *= V[i][(x >> i) & 1]
                coef[(x >> j) & 1] += pr
            V[j] = coef / (np.linalg.norm(coef) + 1e-300)
        best = max(best, np.linalg.norm(coef))
    return best
rng = np.random.default_rng(1)
res = {N: F5(N, rng) for N in W.ROWS}
print(json.dumps(res))

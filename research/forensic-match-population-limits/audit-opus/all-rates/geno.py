"""Extension engine: genotype match (four gametes, unordered) for L loci, both schemes, exact in q=1-u and c=1/(2N).
State: for each locus a set of disjoint blocks of gametes, each block required to be monomorphic.
Stored as {label type (block id per locus, 0 = not involved): multiplicity}."""
import sys, itertools, pickle
from fractions import Fraction as Q
from collections import Counter, defaultdict
from itertools import product, permutations
from functools import lru_cache
from multiprocessing import Pool
L = 2

@lru_cache(None)
def canon(st):
    """st: sorted tuple of (type, mult). minimise over renaming blocks in each locus and permuting loci"""
    L_ = len(st[0][0]) if st else L
    nb = [max([t[l] for t, _ in st], default=0) for l in range(L_)]
    best = None
    for pl in permutations(range(L_)):
        for ren in product(*[list(permutations(range(1, nb[l]+1))) for l in range(L_)]):
            s = tuple(sorted((tuple(0 if t[l] == 0 else ren[l][t[l]-1] for l in pl), m) for t, m in st))
            if best is None or s < best: best = s
    return best
def from_blocks(blocks):
    """blocks[l] = list of sets of labels"""
    ty = defaultdict(lambda: [0]*len(blocks))
    for l, bs in enumerate(blocks):
        for i, b in enumerate(bs):
            for v in b: ty[v][l] = i+1
    return canon(tuple(sorted(Counter(tuple(t) for t in ty.values()).items())))
def image(blocks, lab):
    out = []
    for l, bs in enumerate(blocks):
        cur = []
        for b in bs:
            s = {lab[v, l] for v in b}; keep = []
            for t in cur:
                if t & s: s |= t
                else: keep.append(t)
            cur = keep+[s]
        out.append([b for b in cur if len(b) > 1])
    return from_blocks(out)
def pmul(a, b):
    r = [Q(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def padd(a, b):
    n = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(n)]
def unpack(st):
    L_ = len(st[0][0]); blocks = [defaultdict(set) for _ in range(L_)]; inv = []; v = 0
    for t, m in st:
        for _ in range(m):
            inv.append([l for l in range(L_) if t[l]])
            for l in inv[-1]: blocks[l][t[l]].add(v)
            v += 1
    return [list(b.values()) for b in blocks], inv
def trans(arg):
    st, mode = arg
    blocks, inv = unpack(st); n = len(inv); lab = {}; cnt = Counter(); k = sum(map(len, inv))
    def recM(v, s, w):
        if v == n: cnt[image(blocks, lab), n-s, s] += w; return
        for b in range(s+1):
            for bits in product((0, 1), repeat=len(inv[v])):
                if b == s and bits[0]: continue
                for l, t in zip(inv[v], bits): lab[v, l] = 2*b+t
                recM(v+1, max(s, b+1), w*(2 if b == s else 1))
    def recU(v, us, sl, w):
        if v == n: cnt[image(blocks, lab), sl-us, us] += w; return
        for bits in product((0, 1), repeat=len(inv[v])):
            if bits[0]: continue
            two = 1 in bits
            for x in range(us+1):
                u1 = max(us, x+1)
                for y in (range(u1+1) if two else (0,)):
                    for l, t in zip(inv[v], bits): lab[v, l] = y if t else x
                    recU(v+1, max(u1, y+1) if two else u1, sl+1+two, 2*w)
    (recM(0, 0, 1) if mode == 'M' else recU(0, 0, 0, 1))
    out = defaultdict(lambda: [Q(0)])
    for (h, d, s), w in cnt.items():
        p = [Q(w*(2**d if mode == 'M' else 1), 2**k)]
        for j in range(s): p = pmul(p, [Q(1), Q(-(2*j if mode == 'M' else j))])
        out[h] = padd(out[h], [Q(0)]*d+p)
    return st, k, {h: p for h, p in out.items() if any(p)}
def target(L_):
    S = [{0, 2}, {1, 3}]; X = [{0, 3}, {1, 2}]; A = [{0, 1, 2, 3}]
    tot = Counter()
    for ch in product('SXA', repeat=L_):
        tot[from_blocks([{'S': S, 'X': X, 'A': A}[c] for c in ch])] += (-1)**ch.count('A')
    return tot
def closure(starts, mode, procs=8):
    T = {}; todo = [s for s in starts]
    with Pool(procs) as P:
        while todo:
            new = set()
            for st, k, o in P.imap_unordered(trans, [(s, mode) for s in todo]):
                T[st] = (k, o); new |= set(o)
            todo = [s for s in new if s and s not in T]
    return T
def ev(p, c):
    s = 0
    for a in reversed(p): s = s*c+a
    return s
def solve(A, b):
    n = len(A); A = [r[:]+[x] for r, x in zip(A, b)]
    for i in range(n):
        p = next(j for j in range(i, n) if A[j][i]); A[i], A[p] = A[p], A[i]
        for j in range(i+1, n):
            if A[j][i]:
                f = A[j][i]/A[i][i]; A[j] = [x-f*y if y else x for x, y in zip(A[j], A[i])]
    x = [0]*n
    for i in reversed(range(n)): x[i] = (A[i][n]-sum(A[i][j]*x[j] for j in range(i+1, n) if A[i][j]))/A[i][i]
    return x
def prob(T, tg, N, u):
    c = Q(1, 2*N); q = 1-u; m = {(): Q(1)}
    for k in sorted({T[s][0] for s in T}):
        ss = [s for s in T if T[s][0] == k]
        M = {s: {h: ev(p, c) for h, p in T[s][1].items()} for s in ss}
        A = [[(s == t)-q**k*M[s].get(t, 0) for t in ss] for s in ss]
        # states with more labels than 2N have undefined value; the coefficients leading to them vanish at such c
        b = [q**k*sum(w*m[h] for h, w in M[s].items() if h in m and w) for s in ss]
        m.update(zip(ss, solve([list(map(Q, r)) for r in A], b)))
    return sum(w*m[s] for s, w in tg.items())
if __name__ == '__main__':
    T = {m: closure(list(target(2)), m) for m in 'UM'}
    for m in 'UM':
        ks = Counter(T[m][s][0] for s in T[m]); print(m, 'states', len(T[m]), 'by involved copies', sorted(ks.items()))
        for s in T[m]: assert sum(ev(p, Q(1, 22)) for p in T[m][s][1].values()) == 1
    pickle.dump(T, open(sys.argv[1], 'wb'))
    T1 = {m: closure(list(target(1)), m) for m in 'UM'}
    print('Paper Table 5, N=10000, L=2:')
    for u in (Q(1,10), Q(1,40), Q(1,100), Q(1,200), Q(1,1000), Q(1,10000)):
        p = prob(T1['U'], target(1), 10000, u); assert p == prob(T1['M'], target(1), 10000, u)
        a, b = prob(T['U'], target(2), 10000, u), prob(T['M'], target(2), 10000, u)
        print('  %g  %.5g %.5g %.4f' % (u, a/p**2, b/p**2, b/a))
    print('u->1, N=2 (2176/1549=%.6f):' % (2176/1549), float(prob(T['M'], target(2), 2, 1-Q(1,10**6))/prob(T['U'], target(2), 2, 1-Q(1,10**6))))

"""Independent SAT model: does there exist an STS on Z_v invariant under x->x+s in which no K cyclically
consecutive points contain a block?  Variables = orbits of admissible blocks under <s>; each pair-orbit
(distance d, shorter-arc start mod s) must be covered exactly once.  Exhaustive (complete) SAT decision.
Usage: sat_model.py v s K [timeout_s]"""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def model(v, s, K):
    H = v // 2
    def key(x, y):
        d = (y - x) % v
        if d > H:
            x, d = y, v - d
        return (d, x % s)
    orbits = {}
    for a in range(s):          # every orbit has a member containing a point in [0,s)
        for b in range(a+1, v):
            for c in range(b+1, v):
                g = max(b-a, c-b, v-c+a)
                if v - g + 1 <= K:
                    continue  # block lies inside a K-window: forbidden
                ks = frozenset((key(a, b), key(a, c), key(b, c)))
                orbits.setdefault(ks, (a, b, c))
    # note: an orbit's key set determines it? two distinct orbits with same 3 keys would cover the same
    # pair-orbits; keep both by keying on canonical block instead.
    return orbits

def canon(B, v, s):
    best = None
    for j in range(0, v, s):
        T = tuple(sorted((x + j) % v for x in B))
        if best is None or T < best:
            best = T
    return best

def build(v, s, K):
    H = v // 2
    def key(x, y):
        d = (y - x) % v
        if d > H:
            x, d = y, v - d
        return (d, x % s)
    seen = {}
    for a in range(s):
        for b in range(a+1, v):
            for c in range(b+1, v):
                g = max(b-a, c-b, v-c+a)
                if v - g + 1 <= K:
                    continue
                C = canon((a, b, c), v, s)
                if C in seen:
                    continue
                ks = [key(C[0], C[1]), key(C[0], C[2]), key(C[1], C[2])]
                seen[C] = set(ks)   # short orbit -> all 3 keys equal -> set size 1
    return seen

def solve(v, s, K, timeout=None):
    t0 = time.time()
    orb = build(v, s, K)
    pool = IDPool()
    var = {C: pool.id(('o', C)) for C in orb}
    bykey = {}
    forbid = []
    for C, ks in orb.items():
        if len(ks) == 2:
            forbid.append(var[C])
            continue  # impossible orbit type (would double-cover a pair-orbit)
        for k in ks:
            bykey.setdefault(k, []).append(var[C])
    keys = [(d, c) for d in range(1, v//2+1) for c in range(s)]
    S = Cadical153()
    top = pool.top
    for x in forbid: S.add_clause([-x])
    for k in keys:
        lits = bykey.get(k, [])
        if not lits:
            return 'UNSAT(trivial: key %s uncoverable)' % (k,), len(orb), time.time()-t0, None
        enc = CardEnc.equals(lits=lits, bound=1, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        S.append_formula(enc.clauses)
    res = S.solve()
    sol = None
    if res:
        m = set(l for l in S.get_model() if l > 0)
        sol = [C for C, x in var.items() if x in m]
    return ('SAT' if res else 'UNSAT'), len(orb), time.time()-t0, sol

def develop_check(v, s, K, sol):
    blocks = set()
    for C in sol:
        for j in range(0, v, s):
            blocks.add(tuple(sorted((x + j) % v for x in C)))
    pairs = set()
    for a, b, c in blocks:
        assert v - max(b-a, c-b, v-c+a) + 1 > K
        for p in ((a, b), (a, c), (b, c)):
            assert p not in pairs
            pairs.add(p)
    assert len(pairs) == v*(v-1)//2
    return len(blocks)

if __name__ == '__main__':
    v, s, K = map(int, sys.argv[1:4])
    r, n, dt, sol = solve(v, s, K)
    extra = ''
    if sol is not None:
        nb = develop_check(v, s, K, sol)
        extra = ' verified STS with %d blocks' % nb
    print(f'v={v} s={s} K={K} U={(5*v+19)//18}: {r}  orbits={n}  {dt:.1f}s{extra}', flush=True)

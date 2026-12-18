#!/usr/bin/env python3
"""Independent brute-force check of the model and of every lemma in proof.md.

For every k <= KMAX and every one of the 64 floor types it computes C_k(type) by
breadth-first search in the state graph of the generalised puzzle (no use of the
gate decomposition), and then checks
  (1) C_k(N,N,N) = A055622(k), to either target peg;
  (2) Lemma 1 (S1 symmetry, S2 monotonicity, S3 triangle inequality, S4);
  (3) Lemma 2 (C_k = min(D_k, V_k));
  (4) Proposition 3 (the eleven linear formulas).
Usage: python3 verify_bfs.py [KMAX]   (default 14; pure Python; KMAX=14 takes about a minute.
The legal state graph is sparse, so the search is far cheaper than 3^k.)
"""
import sys
from itertools import product
INF = float('inf')
N = None
FL = (N, 0, 1, 2)
TYPES = list(product(FL, FL, FL))
OEIS = [1,3,7,19,43,99,235,535,1239,2879,6619,15323,35451,81823,189263,437543,1011059,2337731,5403987,12491223,28877687,66755519,154315883,356738411,824668747,1906384015,4407016991,10187707927,23550975203]

def sh(f):
    return N if f is N else (f + 1) % 3

def bfs(k, floors, src=0):
    """floors: absolute colours (or None) under pegs 0,1,2.  Disk d has colour d % 3.
    Returns {target peg: distance} from the perfect tower on src (inf if illegal)."""
    def ok_on(d, peg_stack, p):            # may disk d be put on top of peg p ?
        if peg_stack:
            y = peg_stack[-1]
            return y > d and (y - d) % 3 != 0
        return floors[p] is N or (d - floors[p]) % 3 != 0
    res = {t: INF for t in range(3) if t != src}
    tower = tuple(range(k, 0, -1))
    if k == 0:
        return {t: 0 for t in res}
    def legal_tower(p):
        return floors[p] is N or (k - floors[p]) % 3 != 0
    if not legal_tower(src):
        return res
    start = tuple(tower if p == src else () for p in range(3))
    seen = {start}; frontier = [start]; d = 0
    while frontier:
        nxt = []
        for st in frontier:
            for t in res:
                if len(st[t]) == k and res[t] == INF: res[t] = d
            for i in range(3):
                if not st[i]: continue
                x = st[i][-1]
                for j in range(3):
                    if i == j or not ok_on(x, st[j], j): continue
                    l = list(st); l[i] = st[i][:-1]; l[j] = st[j] + (x,); s2 = tuple(l)
                    if s2 not in seen: seen.add(s2); nxt.append(s2)
        frontier = nxt; d += 1
    return res

def C_bfs(k, typ):
    """C_k(alpha,beta,gamma): source peg 0, target peg 1, other peg 2."""
    floors = [N if f is N else (f + k) % 3 for f in typ]
    r = bfs(k, floors, 0)
    return r[1], r[2], floors

def main():
    KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    C = [dict() for _ in range(KMAX + 1)]
    for k in range(KMAX + 1):
        for (a, b, c) in TYPES:
            to1, to2, _ = C_bfs(k, (a, b, c))
            C[k][(a, b, c)] = to1
            C[k].setdefault(('chk', a, c, b), to2)   # same search, target = other peg
        # relabelling consistency: distance to the 'other' peg is the type with beta,gamma swapped
        for (a, b, c) in TYPES:
            assert C[k][(a, b, c)] == C[k][('chk', a, b, c)], (k, a, b, c)
        print('k=%d: BFS done for 64 types' % k, flush=True)
    # (1) OEIS
    for k in range(1, KMAX + 1):
        assert C[k][(N, N, N)] == OEIS[k - 1], k
    print('(1) C_k(N,N,N) = A055622(k) for k <= %d (both target pegs)' % KMAX)
    # (2) Lemma 1
    for k in range(KMAX + 1):
        for (a, b, c) in TYPES:
            v = C[k][(a, b, c)]
            assert v == C[k][(b, a, c)]                                   # S1
            for i in range(3):                                            # S2
                t = [a, b, c]; t[i] = N
                assert C[k][tuple(t)] <= v
            assert v <= C[k][(a, c, b)] + C[k][(c, b, a)]                  # S3
            if k >= 1 and (a == 0 or b == 0): assert v == INF             # S4
    print('(2) Lemma 1 (S1-S4) holds for k <= %d' % KMAX)
    # (3) Lemma 2
    for k in range(1, KMAX + 1):
        P = C[k - 1]
        for (a, b, c) in TYPES:
            if a == 0 or b == 0:
                D = V = INF
            else:
                D = P[(1, sh(c), sh(b))] + 1 + P[(sh(c), 1, sh(a))]
                V = INF if c == 0 else P[(1, sh(b), sh(c))] + P[(sh(b), sh(a), 1)] + P[(sh(a), 1, sh(c))] + 2
            assert C[k][(a, b, c)] == min(D, V), (k, a, b, c)
    print('(3) Lemma 2 (C_k = min(D_k,V_k)) holds for all 64 types, 1 <= k <= %d' % KMAX)
    # (4) Proposition 3
    from linear_system import RULES, key
    for k in range(1, KMAX + 1):
        for name, (const, subs, kmin) in RULES.items():
            if k < kmin: continue
            assert C[k][key(name)] == const + sum(C[k - 1][key(s)] for s in subs), (k, name)
    print('(4) Proposition 3 (eleven linear formulas) holds for k <= %d' % KMAX)
    print('ALL BFS CHECKS PASSED')

if __name__ == '__main__':
    main()

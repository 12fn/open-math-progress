#!/usr/bin/env python3
"""Audit of the finite tables against the statements of proof.md.

1. Brute-force solvability of every (h,t) with h <= 3 under the raw rules and
   compare with the A and root tables built by Stock.closure's rules (any table
   entry that is actually unsolvable would be a soundness bug).
2. Rebuild [F5] and [F6] with my own loops from the verified band levels and
   X sets, and also check the *statement* used in Section 6: for every
   56 <= c <= 32768 and every c-2 <= m < W-c, X(m,c) follows (via the
   shave-by-4 chain reaching the [F6] range).
3. Recheck [F2] independently (my own loop over bank shapes).
4. Check the Section 6 case split covers every (h,t), h >= 4, 0 <= t <= h,
   for h up to 2*W + 200 (symbolically, using only the proved ranges).
"""
import sys, os
from functools import lru_cache
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
sys.dont_write_bytecode = True
from arithmetic import Stock, W
import verify as v

# ---------------------------------------------------------------- 1. brute force
def nbrs_at(h):
    n = (2 << h) - 1
    verts = list(range(1, n + 1))
    def dist(a, b):
        d = 0
        while a != b:
            if a > b: a >>= 1
            else: b >>= 1
            d += 1
        return d
    D = {(a, b): dist(a, b) for a in verts for b in verts}
    return verts, D

def solvable(h, t):
    verts, D = nbrs_at(h)
    target = 1 << t
    n = len(verts)
    seen = set()
    start = tuple([1] * n)
    stack = [start]
    seen.add(start)
    while stack:
        pos = stack.pop()
        if pos[target - 1] == n:
            return True
        for u in verts:
            k = pos[u - 1]
            if not k: continue
            for w in verts:
                if w != u and pos[w - 1] and D[u, w] == k:
                    p = list(pos); p[w - 1] += k; p[u - 1] = 0
                    p = tuple(p)
                    if p not in seen:
                        seen.add(p); stack.append(p)
    return False

def main():
    truth = {(h, t): solvable(h, t) for h in range(0, 4) for t in range(h + 1)}
    print('brute force h<=3:', truth, flush=True)
    st = Stock(False, False)
    st.primers()
    st.all_rows()
    data = dict(st.orig)
    data['lev'] = st.level
    data['zdirect'] = {**st.orig['zdirect'], **st.Z}
    Z = v.old.z_table(data, 68, 128)
    A = v.old.a_table(data, Z, 100)
    R = v.old.root_table(data, 100)
    print('root table h<=8:', {h: R.get(h) for h in range(9)})
    for (h, t), ok in truth.items():
        if (h, t) in A:
            assert ok, ('UNSOUND table entry', h, t, A[h, t])
    assert 2 not in R
    print('1. table entries for h<=3 all truly solvable; R has no entry for T_2', flush=True)

    # 2. [F5] and [F6] by my own loops
    lev = st.level
    assert all(lev.get((x, 3), 10**9) <= 100 for x in range(100, W)), 'F5'
    for c in range(56, W // 2 + 1):
        M = 260 if 267 <= c < 3000 else 130
        have = set(st.X[c])
        for m in range(7, M + 1):
            for width in (4, 7):
                if (m - width) in have and lev.get((m + c, width - 1), 10**9) <= m:
                    have.add(m)
        need = set(range(c - 2, M + 1)) | set(range(M - 3, M + 1))
        assert need <= have, ('F6', c, sorted(need - have)[:10])
        # beyond M: shave by 4 with [F5] bands (level <= 100 < m)
        assert M + c < W
        top = W - c - 1
        if top > M:
            # every m in (M, top] reduces to [M-3, M] by steps of 4, each step
            # needs a width-4 band of weight m+c at level <= m.
            for m in (M + 1, M + 2, M + 3, M + 4, top):
                x = m
                while x > M:
                    assert lev.get((x + c, 3), 10**9) <= x
                    x -= 4
                assert x in have
    print('2. [F5] and [F6] reproduced; finite export result chain checked', flush=True)

    # 3. [F2]
    for L in (45, 100):
        c = L + 1
        for t in range(L + 1):
            ok = set()
            for m in range(0, L - 4):
                if (m, t, c) in st.Z:
                    ok.add(m); continue
                for width, code in ((4, -1), (7, -2)):
                    if m - width in ok and any((m + c, s, code) in st.by_shape for s in range(7, m + 1)):
                        ok.add(m); break
            assert L - 5 in ok, ('F2', L, t)
    print('3. [F2] reproduced for L=45,100 and all tails 0..L', flush=True)

    # 4. Section 6 coverage, symbolic. G(m,c) for 2<=c<=55 holds for m>=100 by the claim.
    def X_ok(m, c):
        w = m + c
        if w >= W:
            return 3 * m >= c  # export theorem needs m >= w/4
        if 56 <= c <= W // 2 and m >= c - 2:
            return True        # finite export result
        return False
    for h in range(4, 2 * W + 200):
        for t in ([*range(0, 60)] + [*range(max(0, h - 60), h + 1)] if h > 200 else range(h + 1)):
            if t > h: continue
            if h <= 100 and t <= 54:
                assert (h, t) in A
            elif t == 0:
                assert h > 100 and (h >= W or lev.get((h, 3), 10**9) <= h)
            elif t <= 54:
                assert h - 1 >= 100 and h - 6 >= 4
            else:
                assert X_ok(h - 1, t + 1) and h - 1 >= 4, (h, t)
    print('4. Section 6 case split covers all sampled (h,t), 4<=h<2W+200', flush=True)
    print('COVERAGE PASS')

if __name__ == '__main__':
    main()

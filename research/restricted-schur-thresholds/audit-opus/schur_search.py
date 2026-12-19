#!/usr/bin/env python3
"""Independent exact decision procedure for restricted generalized Schur numbers.

Written from the paper's definitions only (no imports from the audited files).

A k-term solution: x_1+...+x_k = y with all x_i, y in one colour class, x_i positive.
mode 'exact':   the x_i take exactly l distinct values   (c(S) = l+1, p.2 definition)
mode 'atleast': the x_i take at least l distinct values  (c(S) >= l+1, intended tilde)
mode 'literal': c(S) >= l, i.e. at least l-1 distinct summand values (p.12 as printed)

colourable(l,k,n,mode) decides whether [n] has a 2-colouring with no monochromatic
solution. DPLL with exact propagation: sums reachable from the currently coloured
elements of a class are forced into the other class (order-independent, since the
reachable-sum set is a function of the coloured set only).
"""
import sys

def make(l, k, n, mode):
    if mode == 'literal':
        dl, atleast = l - 1, True
    else:
        dl, atleast = l, (mode == 'atleast')
    mask = (1 << (n + 1)) - 1
    m = k - dl

    def add(F, x):
        # F: dict (cnt, d) -> bitset of sums. returns new dict with element x usable.
        G = dict(F)
        for (cnt, d), bits in F.items():
            nd = d + 1
            if nd > dl:
                if not atleast:
                    continue
                nd = dl
            for t in range(1, k - cnt + 1):
                nc = cnt + t
                # feasibility: need dl - nd more distinct values in k - nc slots
                if dl - nd > k - nc:
                    break
                if not atleast and (nc - nd) > m:
                    break
                sh = (bits << (t * x)) & mask
                if not sh:
                    break
                key = (nc, nd)
                G[key] = G.get(key, 0) | sh
        return G

    return add, mask, dl


def colourable(l, k, n, mode='exact', want_colouring=False, node_limit=None):
    add, mask, dl = make(l, k, n, mode)
    full = (k, dl)
    sys.setrecursionlimit(100000)
    stats = {'nodes': 0}

    def R(F):
        return F.get(full, 0)

    # state: col array (0 unassigned, 1 red, 2 blue), F[1], F[2]
    def assign(col, F, x, c):
        """assign x colour c and propagate; return (col, F) or None on conflict."""
        col = list(col)
        F = {1: F[1], 2: F[2]}
        queue = [(x, c)]
        while queue:
            y, cy = queue.pop()
            if col[y] == cy:
                continue
            if col[y] != 0:
                return None
            if (R(F[cy]) >> y) & 1:
                return None
            col[y] = cy
            old = R(F[cy])
            F[cy] = add(F[cy], y)
            new = R(F[cy])
            # conflict: some z coloured cy is now a cy-sum
            other = 3 - cy
            if new & ~old:
                diff = new & ~old
                # forced: every z in diff must be `other`
                if diff & R(F[other]):
                    return None
                z = diff
                while z:
                    low = z & -z
                    p = low.bit_length() - 1
                    z ^= low
                    if col[p] == cy:
                        return None
                    if col[p] == 0:
                        queue.append((p, other))
        return col, F

    init = {1: {(0, 0): 1}, 2: {(0, 0): 1}}
    col0 = [0] * (n + 1)
    st = assign(col0, init, 1, 1)  # WLOG 1 is red
    if st is None:
        return (False, None, stats)

    def dfs(st):
        stats['nodes'] += 1
        if node_limit and stats['nodes'] > node_limit:
            raise RuntimeError('node limit')
        col, F = st
        try:
            x = col.index(0, 1)
        except ValueError:
            return col
        for c in (1, 2):
            s2 = assign(col, F, x, c)
            if s2 is not None:
                r = dfs(s2)
                if r is not None:
                    return r
        return None

    res = dfs(st)
    return (res is not None, res, stats)


def check_colouring(l, k, col, mode):
    """Brute verification that a colouring has no monochromatic solution (independent DP)."""
    n = len(col) - 1
    add, mask, dl = make(l, k, n, mode)
    for c in (1, 2):
        F = {(0, 0): 1}
        for x in range(1, n + 1):
            if col[x] == c:
                F = add(F, x)
        Rc = F.get((k, dl), 0)
        for y in range(1, n + 1):
            if col[y] == c and (Rc >> y) & 1:
                return False
    return True


def P(l, k):
    return k * k + ((l + 1) * (l - 2) // 2 + 2) * k + l * (l - 2)


if __name__ == '__main__':
    l, k, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else P(l, k)
    ok, col, st = colourable(l, k, n, mode)
    print(l, k, mode, n, 'colourable' if ok else 'forced', st['nodes'])
    if ok:
        assert check_colouring(l, k, col, mode)
        print(''.join('RB'[c - 1] for c in col[1:]))

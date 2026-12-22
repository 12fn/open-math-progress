"""Independent referee oracle (does not import the grind's code).

1. Joint (h, cycle type) distribution via the APA-style gene-insertion recurrence
   on full partitions (m A_{m+1} = L_u A_m), validated against literal BFS dumps.
2. k-break distance via the Alekseyev-Pevzner style packing: s = max number of
   disjoint nonempty groups of cycles with half-length sum = 1 mod (k-1), found by
   brute-force search over the ACTUAL multiset (no residue shortcut, no size bound).
3. Tables H_k^h(n,d) compared against BFS dumps and against the grind's rows.tsv.
"""
import sys, os, glob
from collections import defaultdict
from functools import lru_cache
from math import ceil

def insertion(nmax):
    A = {(1, (1,)): 1}  # A_1 = u P_1
    out = {1: dict(A)}
    for m in range(1, nmax):
        new = defaultdict(int)
        for (h, p), c in A.items():
            p = list(p)
            L = len(p)
            for i in range(L):
                a = p[i]
                rest = p[:i] + p[i+1:]
                # splits: a * sum_{i=1}^a P_i P_{a+1-i}
                for t in range(1, a + 1):
                    new[(h, tuple(sorted(rest + [t, a + 1 - t], reverse=True)))] += a * c
                key = tuple(sorted(rest + [a + 1], reverse=True))
                new[(h, key)] += a * a * c
                new[(h + 1, key)] += a * c
                for j in range(L):
                    if j == i:
                        continue
                    b = p[j]
                    rest2 = [p[t] for t in range(L) if t != i and t != j]
                    new[(h, tuple(sorted(rest2 + [a + b + 1], reverse=True)))] += 2 * a * b * c
        A = {}
        for key, v in new.items():
            assert v % m == 0, (m, key, v)
            if v:
                A[key] = v // m
        out[m + 1] = dict(A)
    return out

def s_value(parts, q):
    if q == 1:
        return len(parts)
    from collections import Counter
    from itertools import product
    def key(c): return tuple(sorted(c.items()))
    @lru_cache(maxsize=None)
    def best(rem):
        # rem: tuple of (length, multiplicity); exhaustive over sub-multisets of ACTUAL lengths
        if not rem:
            return 0
        items = list(rem)
        (a, ma), others = items[0], items[1:]
        c0 = dict(rem); c0[a] -= 1
        if not c0[a]: del c0[a]
        res = best(tuple(sorted(c0.items())))      # discard one copy of the first length
        pool = sorted(c0.items())
        for pick in product(*[range(m + 1) for _, m in pool]):
            if (a + sum(l * t for (l, _), t in zip(pool, pick))) % q != 1 % q:
                continue
            left = tuple((l, m - t) for (l, m), t in zip(pool, pick) if m - t)
            res = max(res, 1 + best(left))
        return res
    return best(tuple(sorted(Counter(parts).items())))

def table_from_joint(joint, n, k):
    q = k - 1
    H = defaultdict(int)
    for (h, p), c in joint.items():
        s = s_value(p, q)
        d = ceil((n - s) / q)
        H[(h, d)] += c
    return H

def load_bfs(path):
    joint, H = defaultdict(int), defaultdict(int)
    dist_by_type = defaultdict(set)
    for line in open(path):
        cnt, rest = line.strip().split(None, 1)
        h, ty, d = rest.split('\t')
        p = tuple(int(x) for x in ty.split(','))
        joint[(int(h), p)] += int(cnt)
        H[(int(h), int(d))] += int(cnt)
        dist_by_type[p].add(int(d))
    return joint, H, dist_by_type

def load_rows():
    rows = defaultdict(dict)
    f = os.path.join(os.path.dirname(__file__), '..', 'certificates', 'rows.tsv')
    for line in open(f):
        if line.startswith('n'):
            continue
        a = list(map(int, line.split()))
        n, k, h = a[:3]
        for d, c in enumerate(a[3:]):
            if c:
                rows[(n, k)][(h, d)] = c
    return rows

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    ins = insertion(nmax)
    here = os.path.dirname(os.path.abspath(__file__))
    fails = 0
    # (a) BFS dumps vs insertion joint and vs formula
    for path in sorted(glob.glob(os.path.join(here, 'out', 'bfs_*.txt'))):
        n, k = map(int, os.path.basename(path)[4:-4].split('_'))
        joint, H, dbt = load_bfs(path)
        ok_joint = dict(joint) == ins[n]
        ok_fn = all(len(v) == 1 for v in dbt.values())
        Hf = table_from_joint(ins[n], n, k)
        ok_H = {x: y for x, y in H.items() if y} == {x: y for x, y in Hf.items() if y}
        print(f'BFS n={n} k={k}: joint==insertion {ok_joint}, d function of cycle type {ok_fn}, formula table==BFS {ok_H}')
        fails += not (ok_joint and ok_fn and ok_H)
    # (b) rows.tsv vs independent insertion + brute packing
    rows = load_rows()
    for (n, k), R in sorted(rows.items()):
        if n > nmax:
            continue
        Hf = table_from_joint(ins[n], n, k)
        ok = R == {x: y for x, y in Hf.items() if y}
        print(f'rows.tsv n={n} k={k}: match {ok}')
        fails += not ok
    print('FAILS', fails)

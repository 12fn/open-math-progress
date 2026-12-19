"""Direct combinatorial enumeration of overcolored partition k-tuples (audit-opus).

One component: a partition of n; each part j receives one of s colors (j odd) or r colors (j even);
the first occurrence of each distinct colored part (j, color) may be overlined.
A k-tuple is k such objects with total weight n.  We literally generate the objects.
"""
import sys
from itertools import product
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from ser import int_B


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def objects(n, r, s):
    """Yield every overcolored partition of n as a frozen canonical tuple of (part, color, overlined, count)."""
    for lam in partitions(n):
        parts = sorted(set(lam))
        mult = {p: lam.count(p) for p in parts}
        # distribute each multiplicity of part p among its colors (weak compositions)
        per_part = []
        for p in parts:
            ncol = r if p % 2 == 0 else s
            opts = []
            for comp in compositions(mult[p], ncol):
                # overline choice for each color actually used
                used = [c for c in range(ncol) if comp[c] > 0]
                for ov in product((0, 1), repeat=len(used)):
                    od = dict(zip(used, ov))
                    opts.append(tuple((p, c, od[c], comp[c]) for c in used))
            per_part.append(opts)
        for choice in product(*per_part):
            yield tuple(x for blk in choice for x in blk)


def compositions(m, ncol):
    if ncol == 1:
        yield (m,)
        return
    for i in range(m + 1):
        for rest in compositions(m - i, ncol - 1):
            yield (i,) + rest


def single_counts(r, s, N):
    out = []
    for n in range(N + 1):
        objs = set(objects(n, r, s))
        cnt = sum(1 for _ in objects(n, r, s))
        assert cnt == len(objs), "duplicate object generated"
        out.append(cnt)
    return out


def tuple_counts(r, s, k, N):
    one = single_counts(r, s, N)
    res = [1] + [0] * N
    for _ in range(k):
        new = [0] * (N + 1)
        for i in range(N + 1):
            for j in range(N + 1 - i):
                new[i + j] += res[i] * one[j]
        res = new
    return res


def brute_tuples(r, s, k, n):
    """Fully explicit: enumerate all k-tuples of objects of total weight n."""
    by_w = [list(objects(w, r, s)) for w in range(n + 1)]
    total = 0
    def rec(i, rem):
        nonlocal total
        if i == k:
            if rem == 0:
                total += 1
            return
        for w in range(rem + 1):
            for _ in by_w[w]:
                rec(i + 1, rem - w)
    rec(0, n)
    return total


if __name__ == '__main__':
    # Paper's example: b_{1,2}(2) = 10
    print('paper example b_{1,2}(2) =', sum(1 for _ in objects(2, 1, 2)))
    triples = [(5,2,2),(4,4,5),(1,2,2),(3,1,6),(4,1,5),(5,3,2),(4,5,5),(1,3,2),(4,1,9)]
    N = 11
    for (r, s, k) in triples:
        tc = tuple_counts(r, s, k, N)
        gf = int_B(r, s, k, N)
        ok = tc == gf
        print((r, s, k), 'combinatorial == (1.2) for n<=%d:' % N, ok, ' b(10) =', tc[10], 'mod5 =', tc[10] % 5)
        assert ok
    for (r, s, k) in [(1,2,2),(5,2,2),(4,1,5)]:
        for n in range(5):
            bt = brute_tuples(r, s, k, n)
            assert bt == int_B(r, s, k, 4)[n], (r,s,k,n)
    print('fully explicit tuple enumeration agrees for n<=4 on (1,2,2),(5,2,2),(4,1,5)')

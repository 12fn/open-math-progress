"""Independent solver: Sprague-Grundy sum over connected components of the comparability graph
(standard disjunctive-sum theorem), memo on components. No involution/profile symmetry used."""
import sys
def run(n):
    nums = list(range(2, n+1))
    mult = [0]*(n+1); adj = [0]*(n+1)
    for x in nums:
        for y in nums:
            if y % x == 0: mult[x] |= 1 << y
            if (y % x == 0 or x % y == 0) and x != y: adj[x] |= 1 << y
    memo = {}
    def comps(s):
        out = []
        while s:
            b = s & -s; c = b; front = b
            while front:
                nb = 0; f = front
                while f:
                    lb = f & -f; nb |= adj[lb.bit_length()-1]; f ^= lb
                nb &= s & ~c
                c |= nb; front = nb
            out.append(c); s &= ~c
        return out
    def gs(s):
        v = 0
        for c in comps(s):
            v ^= gc(c)
        return v
    def gc(c):
        r = memo.get(c)
        if r is not None: return r
        if c & (c-1) == 0: memo[c] = 1; return 1
        opts = set(); t = c
        while t:
            b = t & -t; t ^= b
            opts.add(gs(c & ~mult[b.bit_length()-1]))
        m = 0
        while m in opts: m += 1
        memo[c] = m; return m
    full = sum(1 << x for x in nums)
    root = gs(full)
    kids = [gs(full & ~mult[x]) for x in nums]
    return root, kids, len(memo)
if __name__ == '__main__':
    import time
    for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
        t = time.time(); r, k, m = run(n)
        print(n, r, *k, flush=True); print('#', n, m, f'{time.time()-t:.1f}s', file=sys.stderr, flush=True)

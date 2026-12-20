"""Literal definition: state = set of surviving numbers; move x removes all surviving multiples of x."""
import sys
from functools import lru_cache
def grundy_literal(n):
    nums = list(range(2, n+1))
    mult = {x: sum(1 << (y-2) for y in nums if y % x == 0) for x in nums}
    @lru_cache(maxsize=None)
    def g(s):
        opts = set(); t = s
        while t:
            b = t & -t; x = b.bit_length() + 1; t ^= b
            opts.add(g(s & ~mult[x]))
        m = 0
        while m in opts: m += 1
        return m
    full = (1 << (n-1)) - 1
    root = g(full)
    kids = [g(full & ~mult[x]) for x in nums]
    return root, kids
if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(1, N+1):
        r, k = grundy_literal(n)
        print(n, r, *k, flush=True)

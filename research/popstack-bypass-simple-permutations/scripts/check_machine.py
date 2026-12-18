"""Lemma 1.2 cross-check: canonical run succeeds  <=>  pi sortable by SOME run of the machine
(exhaustive search over all runs, n<=8)  <=>  pi in Av(B) (Prop. 8.2 of the paper, n<=9)."""
import sys
from itertools import permutations
from functools import lru_cache
from lib import in_class_slow
from machine import run, sortable

def any_run(p):
    n = len(p)
    @lru_cache(None)
    def go(i, out, s1, s2):
        # i entries read, 'out' entries output (must be 1..out), stacks as tuples bottom..top
        if out == n: return True
        for (s, other, first) in ((s1, s2, True), (s2, s1, False)):
            if s:
                k = len(s)
                if tuple(reversed(s)) == tuple(range(out + 1, out + k + 1)):
                    if (go(i, out + k, (), other) if first else go(i, out + k, other, ())): return True
        if i < n:
            x = p[i]
            if x == out + 1 and go(i + 1, out + 1, s1, s2): return True
            if go(i + 1, out, s1 + (x,), s2): return True
            if go(i + 1, out, s1, s2 + (x,)): return True
        return False
    return go(0, 0, (), ())

N = int(sys.argv[1]) if len(sys.argv) > 1 else 9
for n in range(1, N + 1):
    bad = 0; c = 0
    for p in permutations(range(1, n + 1)):
        r = run(p) is not None; c += r
        if n <= 8 and any_run(p) != r: bad += 1
        if in_class_slow(p) != r: bad += 1
    assert sorted(sortable(n)) == sorted(p for p in permutations(range(1, n + 1)) if run(p) is not None)
    print(n, "sortable:", c, "mismatches:", bad, flush=True)

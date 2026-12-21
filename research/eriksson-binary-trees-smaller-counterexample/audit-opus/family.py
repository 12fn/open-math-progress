"""Independent check of the degree-d family on the face a01=0, d=3..6.
Tree: path v1..v_{2d} from root; side child at position i is a leaf if i in {1,2,d+2..2d},
else root of perfect tree of height 2d; v_{2d} also has continuation child = perfect tree height 2d.
DP over ancestor-closed one-sets (a01=0 forces ones closed under ancestors) with k<=K internal ones.
Tracks (k, a10, a11) directly from edges. Then enumerates fibers of jA, j=1..d."""
from functools import lru_cache
import sys

def run(d):
    K = 2*d
    H = 2*d
    def combine(sets):
        out = {(0,0,0)}
        for s in sets:
            out = {(a+x, b+y, c+z) for (a,b,c) in out for (x,y,z) in s if a+x <= K}
        return out
    @lru_cache(None)
    def perf(h):  # set of (k,a10,a11) for subtree of perfect(h) with its root forced 1
        if h == 0: return frozenset({(0,0,0)})
        ch = perf(h-1)
        opt = {(0,1,0)} | {(k,a,b+1) for (k,a,b) in ch}   # child 0 (edge 10) or child 1 (edge 11)
        return frozenset((k+1,a,b) for (k,a,b) in combine([opt,opt]) if k+1 <= K)
    def internal_count_perf(h): return 2**h - 1
    leafset = frozenset({(0,0,0)})
    side_leaf = set([1,2] + list(range(d+2, 2*d+1)))
    # count internal vertices m
    m = 2*d + sum(internal_count_perf(H) for i in range(1,2*d+1) if i not in side_leaf) + internal_count_perf(H)
    E = 2*m
    # DP from bottom of path: path vertex i has children side_i and next (or continuation)
    below = perf(H)  # continuation child, as forced-1 set
    for i in range(2*d, 0, -1):
        side = leafset if i in side_leaf else perf(H)
        opts = []
        for s in (side, below):
            opts.append({(0,1,0)} | {(k,a,b+1) for (k,a,b) in s})
        below = frozenset((k+1,a,b) for (k,a,b) in combine(opts) if k+1 <= K)
    face = {(E,0,0,0)}  # Z: all-zero labeling
    for (k,a10,a11) in below:
        assert a10 + a11 == 2*k
        face.add((E - a10 - a11, 0, a10, a11))
    face = sorted(face)
    A = (E-4,0,1,3); B = (E-4*d,0,d,3*d); Z = (E,0,0,0)
    assert A in face and B in face
    # equality columns (k = 2y)
    eq = [c for c in face if (c[2]+c[3]) == 4*c[2]]
    print(f'd={d}: m={m}, vertices={2*m+1}, face columns with k<=2d: {len(face)}, equality cols k=2y: {eq}')
    def fibers(tgt, j, start):
        if j == 0:
            if all(t == 0 for t in tgt): yield ()
            return
        for idx in range(start, len(face)):
            c = face[idx]
            if all(x <= t for x,t in zip(c,tgt)):
                rest = tuple(t-x for x,t in zip(c,tgt))
                for f in fibers(rest, j-1, idx):
                    yield (c,)+f
    for j in range(1, d+1):
        tgt = tuple(j*x for x in A)
        fib = list(fibers(tgt, j, 0))
        print(f'   j={j}: |fiber of A^j| = {len(fib)}', fib if j==d else '')
        if j < d: assert fib == [(A,)*j]
        else:
            assert sorted(fib) == sorted([(A,)*d, tuple(sorted((B,)+(Z,)*(d-1)))]), fib
    print('   OK: singleton below d, exactly {A^d, B Z^(d-1)} at d (coprime)')

for d in range(3, int(sys.argv[1])+1):
    run(d)

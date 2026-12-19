"""Independent exhaustive two-colouring search. No input data or Schur formulas needed.
python3 -B exact.py [l k [mode]]    mode = exact, relaxed or literal
With no arguments run the grid given in main(). Emit CSV incl. a maximal avoider.
"""
from functools import lru_cache
import csv, sys
from itertools import combinations_with_replacement


def setup(k, l, mode):
    # c(S) is the size of the support of the whole (k+1)-tuple.
    allowed = {'exact': lambda c: c == l + 1,
               'relaxed': lambda c: c >= l + 1,
               'literal': lambda c: c >= l}[mode]
    ds = [d for d in range(1, k+1) if allowed(d+1)]
    assert ds and min(ds) >= 2
    return ds


def search(k, ds, n):
    """Return an avoiding word or None, and the number of binary splits."""
    # DP entry [d,t] is the bitset of sums with d distinct members of one
    # colour and t extra copies among those members, in ANY order.
    mask = (1 << (n+1)) - 1
    stride = k - min(ds) + 1
    zero = [0] * ((max(ds)+1) * stride)
    zero[0] = 1   # empty multiset
    goals = [d*stride+k-d for d in ds]
    # New value contributes 1 through t+1 copies. Precompute the source
    # locations; rows will be updated in descending d for 0/1 processing.
    transitions = []
    for d in range(max(ds), 0, -1):
        for t in range(min(stride, k-d+1)):
            i = d*stride+t
            transitions.append((i, range(i-stride, i-stride-t-1, -1)))
    splits = 0

    def visit(red, blue, rtab, btab, rnew, bnew):
        # red and blue already include the queued assignments.
        while rnew or bnew:
            bit = (rnew | bnew) & -(rnew | bnew)
            x = bit.bit_length()-1
            tab = rtab if rnew & bit else btab
            for dest, src in transitions:
                extra = 0
                for mult, index in enumerate(src, 1):
                    extra |= tab[index] << (mult*x)
                tab[dest] |= extra & mask
            goal = 0
            for g in goals:
                goal |= tab[g]
            if rnew & bit:
                if goal & red:
                    return None
                rnew ^= bit
                bnew |= goal & ~blue
                blue |= goal
            else:
                if goal & blue:
                    return None
                bnew ^= bit
                rnew |= goal & ~red
                red |= goal
        free = mask & ~(red | blue | 1)
        if not free:
            return ''.join('R' if red >> i & 1 else 'B' for i in range(1, n+1))
        nonlocal splits
        splits += 1
        bit = free & -free
        return (visit(red | bit, blue, rtab.copy(), btab.copy(), bit, 0) or
                visit(red, blue | bit, rtab, btab, 0, bit))

    assert n >= 1
    word = visit(2, 0, zero.copy(), zero.copy(), 2, 0)
    return word, splits


def validate(word, k, ds):
    # Separate sumset algorithm: process values in increasing order. Combine
    # subsets with multiplicities via the generating function for each value.
    n = len(word)
    mask = (1 << (n+1))-1
    for col in 'RB':
        reach = {(0,0):1}
        for x,c in enumerate(word, 1):
            if col != c:
                continue
            assert not any((reach.get((k,d),0) >> x) & 1 for d in ds)
            for (used,support),bits in list(reach.items()):
                for i in range(1, k-used+1):
                    key = (used+i, support+1)
                    reach[key] = reach.get(key,0) | ((bits << (i*x)) & mask)


@lru_cache(None)
def solve(k, ds):
    # Exponential search and bisection, without using the claimed answer.
    lo, hi, calls, best = 0, 1, 0, ''
    while True:
        w, edges = search(k, ds, hi)
        calls += 1
        if w is None:
            break
        lo, hi, best = hi, 2*hi, w
    while hi-lo > 1:
        mid = (hi+lo)//2
        w, branches = search(k, ds, mid)
        calls += 1
        if w is None:
            hi, edges = mid, branches
        else:
            lo, best = mid, w
    assert len(best) == hi-1 and best[0] == 'R'
    validate(best, k, ds)
    return hi, edges, calls, best


def brute(k, l, mode, n):
    # Small independent cross-check. Enumerate tuples up to permutation,
    # including the sum itself in c(S), and all colourings with 1 red.
    clauses = set()
    for xs in combinations_with_replacement(range(1, n+1), k):
        if sum(xs) > n:
            continue
        vertices = set(xs + (sum(xs),))
        c = len(vertices)
        if {'exact': c == l+1, 'relaxed': c >= l+1, 'literal': c >= l}[mode]:
            clauses.add(sum(1 << (v-1) for v in vertices))
    return any(all(0 < (a & e) < e for e in clauses)
               for a in range(1, 1 << n, 2))


def main():
    if not __debug__: raise RuntimeError("Use normal Python, assertions required")
    args = sys.argv[1:]
    modes = ['exact','relaxed','literal']
    if args == ['test']:
        count = 0
        for k,l in [(2,2),(3,2),(3,3),(4,3),(4,4)]:
            for mode in modes:
                if l == 2 and mode == 'literal':
                    continue
                for n in range(1, 17):
                    got = search(k,setup(k,l,mode),n)[0] is not None
                    assert got == brute(k,l,mode,n), (k,l,mode,n)
                    count += 1
        print(count, "small brute-force feasibility tests passed")
        return
    if args:
        pairs = [tuple(map(int,args[:2]))]
        if len(args)>2:
            modes = args[2:]
    else:
        pairs = [(l,k) for l in range(3,10) for k in range(l,max(10,l+3))]
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['ell','k','mode','minimum','splits_at_minimum','probes','avoider'])
    for l,k in pairs:
        assert 2 <= l <= k
        for mode in modes:
            ds = tuple(setup(k,l,mode))
            out.writerow([l,k,mode,*solve(k,ds)])
            sys.stdout.flush()

if __name__ == '__main__':
    main()

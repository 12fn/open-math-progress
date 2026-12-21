"""Independent checker: treat design.blocks as a black box, verify STS + s-invariance + window-freeness
at the claimed L(v,s), with my own formula for L. Also confirms the block set is NOT good at L+1? (no: only
checks claimed length). Usage: python3 indep_check.py vmin vmax [extra v list]"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import design

def L_claim(v, s):
    U = (5*v+19)//18
    r = v % 18
    return U - (1 if (s == 1 and r in (9, 15)) or (s == 5 and r == 15) else 0)

def check(v, s):
    K = L_claim(v, s)
    bl = set()
    n = 0
    for T in design.blocks(v, s):
        n += 1
        B = tuple(sorted(x % v for x in T))
        assert len(set(B)) == 3, (v, s, T)
        bl.add(B)
    assert n == len(bl) == v*(v-1)//6, (v, s, n, len(bl))
    # pair coverage via bitmask per point
    cov = [0]*v
    for a, b, c in bl:
        for x, y in ((a, b), (a, c), (b, c)):
            if (cov[x] >> y) & 1:
                raise AssertionError(('repeat pair', v, s, x, y))
            cov[x] |= 1 << y; cov[y] |= 1 << x
    full = (1 << v) - 1
    for x in range(v):
        assert cov[x] | (1 << x) == full, ('missing pair', v, s, x)
    # invariance under +s
    for a, b, c in bl:
        assert tuple(sorted(((a+s) % v, (b+s) % v, (c+s) % v))) in bl, ('not invariant', v, s)
    # window: block contained in some K consecutive cyclic points iff v - maxgap + 1 <= K
    worst = 0
    for a, b, c in bl:
        g = max(b-a, c-b, v-c+a)
        span = v - g + 1  # smallest window containing block
        assert span > K, ('block in window', v, s, (a, b, c), K)
    # count equally spaced blocks
    q = v//3 if v % 3 == 0 else None
    short = sum(1 for a, b, c in bl if q and b-a == q and c-b == q)
    return K, short

def divisors(v):
    return [d for d in range(1, v+1) if v % d == 0]

if __name__ == '__main__':
    vs = []
    if sys.argv[1] == 'list':
        vs = [int(x) for x in sys.argv[2:]]
    else:
        vs = [v for v in range(int(sys.argv[1]), int(sys.argv[2])+1) if v % 6 in (1, 3)]
    tot = 0
    for v in vs:
        for s in divisors(v):
            if len(sys.argv) > 1 and sys.argv[1] == 'list' and v > 450 and not (s in (1,3,5,7,9,15,v) or (s % 3 and v % 18 in (9,15))):
                continue
            K, short = check(v, s)
            tot += 1
            print(v, v % 18, s, K, short, flush=True)
    print('OK', tot, 'pairs')

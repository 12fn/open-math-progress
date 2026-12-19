"""Focused small exhaustions of the dense-interval and mixed-prefix claims."""
from itertools import combinations
from math import comb


def dense():
    intervals = 0
    for l in range(4,8):
        for h in range(4):
            w = 4*(h+l-2)+5+h
            start = (w+1)//2
            for M in (start,start+1):
                # Removing exactly h suffices by inclusion.
                for missing in combinations(range(1,M+1),h):
                    # F[d,m] counts attainable sums (as bits) by support size
                    # d and multiplicity surplus m. Multiply one factor per
                    # available value. Generate all four m's together.
                    F = [[0]*4 for _ in range(l+1)]
                    F[0][0] = 1
                    for a in range(1,M+1):
                        if a in missing:
                            continue
                        for d in range(l,0,-1):
                            prev = F[d-1]
                            g = 0
                            for m in range(4):
                                g = (g | prev[m]) << a
                                F[d][m] |= g
                    for m in range(4):
                        k = l+m
                        lo = k*(h+1)+comb(l,2)
                        hi = k*(M-h)-comb(l,2)
                        required = (1<<(hi+1))-(1<<lo)
                        assert F[l][m] & required == required,(l,m,h,M,missing)
                        intervals += 1
    print('Dense intervals covered:',intervals)


def prefixes():
    count = 0
    for l in range(3,11):
        for s in range(1,l-1):
            j = l-s
            r = l+s
            for blues in combinations(range(1,r),s):
                reds = [x for x in range(1,r+1) if x not in blues]
                assert len(reds)==l and any(b-a==1 for a,b in zip(reds,reds[1:]))
                for m in (1,2,3,4,20):
                    k = l+m
                    X = sum(reds)+m*reds[0]
                    assert X > r+j-1
                    B = sum(range(l,l+s))+m*l
                    assert sum(blues)+m*blues[0] <= B
                    worst = sum(blues)+m*blues[0]+sum(range(X,X+j))
                    Xs = sum(range(s+1,s+l+1))+m*(s+1)
                    Ys = sum(range(1,s+1))+m+sum(range(Xs,Xs+j))
                    assert worst<=Ys,(l,s,m,blues)
                    count += 1
    print('Mixed prefix and surplus pairs passing (4):',count)


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Use normal Python, assertions required')
    dense()
    prefixes()

"""Independent checks of the disjoint pairs and the three-layer test."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product


def groups(m, n, flipped=False):
    # Double the lattice indices. A pleat lies one step from its twist.
    # At a reference twist the longer ray is on the right looking out.
    owner = {}
    for i, j in product(range(n), range(m)):
        hand = (-1)**(i+j+flipped)
        for u, v in [(1,0),(0,1),(-1,0),(0,-1)]:
            p = (2*i+u, 2*j+v)
            q = (p[0]+hand*v, p[1]-hand*u)
            assert owner.setdefault(p,q) == q
    assert len(owner) == 2*m*n+m+n
    by_face = defaultdict(list)
    for p,q in owner.items():
        by_face[q].append(p)
    pairs = {}
    for (x,y), ps in by_face.items():
        assert 1 <= len(ps) <= 2
        if len(ps) == 2:
            (a,b),(c,d) = ps
            assert (a+c,b+d) == (2*x,2*y)
            pairs[(x,y)] = (a!=c, ps)
    return pairs


def check_counts():
    for m,n,flip in product(range(1,17),range(1,17),range(2)):
        pairs = groups(m,n,flip)
        assert len(pairs) == m*n-1
        assert len({p for _,ps in pairs.values() for p in ps}) == 2*len(pairs)
        assert sum(h for h,_ in pairs.values()) == ((m+1)*(n-1)+flip)//2
        # Also test each individual pitch, allowing any subset to be short.
        expected = {(2*i+1,2*r-1): True for i in range(n-1) for r in range(m+1)
                    if (i+r+flip)%2}
        expected.update({(2*c-1,2*j+1): False for j in range(m-1) for c in range(n+1)
                         if not (j+c+flip)%2})
        assert {q:h for q,(h,ps) in pairs.items()} == expected
    print('Pairs and parity verified for 512 grids, including both starting hands')


def check_turns():
    # A continuing sheet cannot separate a turning pair.
    for left,right in product([True,False],repeat=2):
        valid = []
        for order in permutations('BUV'):
            b,u,v = map(order.index,'BUV')
            if (b<u)==left and (b<v)==right and abs(b-u)==abs(b-v)==1:
                valid.append(order)
        assert len(valid) == int(left!=right)
    # Cross-check the two actual through constraints per pair on meshes
    # from the main proof, including tiny margins and unequal pitches.
    from arrays import mirror
    total = 0
    def label(x,y):
        return ('H' if x%2 else 'V',x//2,y//2)
    for k in [1,F(10,9),2]:
        for m,n in [(1,2),(2,1),(2,2),(3,4),(4,3),(4,4)]:
            for gaps in [[F(1,4),F(99,100),F(1,2)],[1,F(1,5),2]]:
                dx,dy = gaps[:n-1],gaps[::-1][:m-1]
                arr,_ = mirror([k+1+x for x in dx],[k+1+y for y in dy],k,
                               tuple(F(k+1,2)+s for s in (F(1,100),1,F(1,8),2)))
                for (x,y),(h,ps) in groups(m,n).items():
                    if (dx[x//2] if h else dy[y//2]) >= 1:
                        continue
                    q = ('Q',x//2,y//2)
                    u,v = [label(*p) for p in ps]
                    assert (q,u,v) in arr.tort and (q,v,u) in arr.tort
                    assert arr.polarity[q,u]==(u,1) and arr.polarity[q,v]==(v,1)
                    total += 1
    print('Six orders checked for each sign pair and', total, 'pairs checked on exact meshes')


if __name__ == '__main__':
    check_counts()
    check_turns()

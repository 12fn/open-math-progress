"""Independent audit of the face. Python 3.10+, no dependencies. Run via check.py."""
from math import comb
from collections import Counter
from itertools import product

def successor(i, width=3):
    return i - i%width + (i+1)%width

def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit

def block_score(r, c, group):
    width, active = (3, 12) if group else (2, 10)
    shift = sum(1 << successor(i,width) for i in members(r & ((1<<active)-1)))
    return r.bit_count()*c.bit_count() + (r & c & ((1<<active)-1)).bit_count() - (shift & c).bit_count()

def local(L,H,g):
    # Enumerate only row masks on the active labels. For each, sort columns by
    # score, counting all ways of cutting at or inside a tie. Neutral rows
    # add a common offset and can be chosen independently.
    n = 12 if g else 10
    hist = Counter()
    for mask in range(1<<n):
        x = mask.bit_count()
        profile = tuple(sorted((block_score(mask,1<<j,g)-x for j in range(H)),reverse=True))
        hist[x,profile] += 1
    best = [[-1]*(H+1) for _ in range(L+1)]
    count = [[0]*(H+1) for _ in range(L+1)]
    for (a,profile),freq in hist.items():
        score = 0
        for y in range(H+1):
            if y:
                last = profile[y-1]
                score += last
                ways = comb(profile.count(last), y-profile.index(last))
            else:
                ways = 1
            for x in range(a,a+L-n+1):
                val = x*y+score
                if val >= best[x][y]:
                    if val > best[x][y]:
                        best[x][y],count[x][y] = val,0
                    count[x][y] += freq*ways*comb(L-n,x-a)
    for x,y in product(range(L+1),range(H+1)):
        assert best[x][y] == x*y+min(x,L-x,y,H-y,4 if g else 5)
    return best,count

def merge(left,right):
    # Count labelled maximizers (arbitrary-precision integers), not just
    # decompositions into block sizes. Do not compress or sort group counts.
    A,C = left
    B,D = right
    width = len(A[0])+len(B[0])-1
    size = len(A)+len(B)-1
    out = [[-1]*width for _ in range(size)]
    num = [[0]*width for _ in range(size)]
    for u,br in enumerate(B):
        for i,ar in enumerate(A):
            mx,n = out[u+i],num[u+i]
            cr = C[i]
            for v,b in enumerate(br):
                d = D[u][v]
                for j,a in enumerate(ar):
                    t = a+b
                    k = j+v
                    if t >= mx[k]:
                        n[k] = (n[k] if t == mx[k] else 0)+cr[j]*d
                        mx[k] = t
    return out,num

def compute(L,H):
    assert __debug__ and min(L,H)>=48
    special,ordinary = local(L,H,0),local(L,H,1)
    best,num = special
    for _ in range(4):
        best,num = merge((best,num),ordinary)
    bulk = total = 0
    for a,b in product(range(1,5*L), range(1,5*H)):
        total += num[a][b]
        k,x = divmod(a,L)
        l,y = divmod(b,H)
        assert 5*best[a][b] > a*b
        assert best[a][b] - H*a - L*b + 5*L*H == best[5*L-a][5*H-b]
        assert num[a][b] == num[5*L-a][5*H-b]
        if k!=l or not x or not y:
            assert best[a][b] == min(H*a,L*b)
        else:
            assert best[a][b] == k*L*H + special[0][x][y]
            if 5<=x<=L-5 and 5<=y<=H-5:
                bulk += 1
                # All these choices win, so equality tests exhaustiveness.
                assert num[a][b] == comb(4,k)*32*comb(L-10,x-5)*comb(H-10,y-5)
            else:
                assert best[a][b] == k*L*H + ordinary[0][x][y]
    print('Maxima and labelled counts OK, rigid sizes',bulk,
          '\nSum of all interior winner counts',total,flush=True)
    return best

if __name__=='__main__':
    compute(50,50)

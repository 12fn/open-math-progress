"""Exact checks of the finite combinatorics in strict-loss.md at N=250.

No floating point, solver, library dependencies or input certificates.
The proof for all L,H >= 48 is in the paper.
"""
from itertools import combinations, product
from collections import Counter
from math import comb

L = 50
N = 5*L
# More than the total number of assignments of ten block sizes.
SHIFT = 64



def require(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def update(table, a, b, score, ways):
    old, count = table.get((a,b), (-10**9,0))
    if score >= old:
        table[a,b] = (score, ways if score > old else count+ways)


def cycle(n):
    """Enumerate every row/column choice in a cycle, retaining counts."""
    out = {}
    for u,v in product(product((0,1), repeat=n), repeat=2):
        value = sum(u[i]*(v[i]-v[(i+1)%n]) for i in range(n))
        update(out, sum(u), sum(v), value, 1)
    return out


def add_tables(left, right):
    out = {}
    for (i,j),(a,c) in left.items():
        for (k,l),(b,d) in right.items():
            update(out, i+k, j+l, a+b, c*d)
    return out


def block(n, reps):
    neutral = L-n*reps
    out = {(0,0):(0,1)}
    for _ in range(reps):
        out = add_tables(out, cycle(n))
    out = add_tables(out, {(a,b):(0,comb(neutral,a)*comb(neutral,b))
                           for a,b in product(range(neutral+1), repeat=2)})
    for (a,b),(v,count) in out.items():
        require(v == min(a,b,L-a,L-b,reps), n, a,b,v)
        out[a,b] = a*b+v, count
    return out


def extend(table, extra):
    """Maximize independently over the possible last-block sizes.

    The low bits count all winning size decompositions exactly.
    All local maximizing counts are checked separately.
    """
    side = len(table)
    best = [[-1]*(side+L) for _ in range(side+L)]
    for (x,y),(value,_) in extra.items():
        inc = value << SHIFT
        for i, prev in enumerate(table):
            row = best[i+x]
            for j, z in enumerate(prev, y):
                val = z+inc
                w = row[j]
                if val >> SHIFT == w >> SHIFT:
                    row[j] = w + (val & ((1 << SHIFT)-1))
                elif val > w:
                    row[j] = val
    return best


def maxima():
    require((L+1)**10 < 1 << SHIFT)
    first, plain = block(2,5), block(3,4)
    # For uniqueness of the partial *special* block, first convolve four
    # ordinary blocks and then record every maximizing special-block size.
    table = [[1]]
    for _ in range(4):
        table = extend(table, plain)
    # In the ordinary blocks, totals kL,kL can attain kL^2 only with
    # matching full groups. Independently check counts at those positions.
    for k in range(5):
        require(table[k*L][k*L] == (k*L**2 << SHIFT)+comb(4,k), k)
    best = extend(table, first)
    for a,b in product(range(1,N), repeat=2):
        k,x = divmod(a,L)
        l,y = divmod(b,L)
        value = best[a][b] >> SHIFT
        if k != l or not x or not y:
            require(value == L*min(a,b), a,b,value)
            continue
        require(value == k*L**2 + first[x,y][0], a,b,value)
        if min(x,y,L-x,L-y) < 5:
            require(first[x,y][0] == plain[x,y][0], a,b)
            continue
        require(best[a][b] == (value << SHIFT)+comb(4,k), a,b)
        require(first[x,y][1] == 32*comb(L-10,x-5)*comb(L-10,y-5), x,y)
        for (i,j),(v,_) in first.items():
            if (i,j) != (x,y) and 0 <= a-i <= 4*L and 0 <= b-j <= 4*L:
                require((table[a-i][b-j] >> SHIFT) + v < value, a,b,i,j)
    print("PASS maxima and special-block rigidity", flush=True)


def rank(rows, prime=1009):
    # A nonzero minor mod prime gives a rational lower bound.
    pivots = {}
    for r in rows:
        r = [x%prime for x in r]
        for i in range(len(r)):
            if not r[i]:
                continue
            if i not in pivots:
                v = pow(r[i], -1, prime)
                pivots[i] = [x*v%prime for x in r]
                break
            r = [(x-r[i]*y)%prime for x,y in zip(r,pivots[i])]
    return len(pivots)


def ranks():
    # Cut and whole-group differences on sum-zero t.
    for h in (1,2,3,4):
        cuts = []
        for S in combinations(range(5),h):
            w = [0]*5
            for i,j in product(range(5), repeat=2):
                if i in S and j not in S:
                    w[i] += 1
                    w[j] += 1
            cuts.append([x-w[-1] for x in w[:-1]])
        require(rank([[x-y for x,y in zip(c,cuts[0])] for c in cuts]) == 4, h)
        require(rank([[int(i in S) for i in range(4)]
                      for S in combinations(range(4),h)]) == (4 if h < 4 else 1), h)
    # Project the active-by-active rectangles onto the
    # nonnegative cycle positions and take differences within a block.
    succ = [3*(i//3)+(i+1)%3 for i in range(12)]
    positions = [(i,j) for i,j in product(range(12), repeat=2) if j != succ[i]]
    for d in (1,2,3,4):
        picks = [S for S in combinations(range(12),d) if len({i//3 for i in S}) == d]
        indicators = [[int(i in S) for i in range(12)] for S in picks]
        require(rank(indicators) == (12 if d < 4 else 9), d)
        for positive in (True,False):
            if not positive and d == 1:
                continue
            rows = []
            for S in picks:
                T = S if positive else tuple(succ[i] for i in S)
                rows.append([int(i in S and j in T) for i,j in positions])
            r = rank([[x-y for x,y in zip(c,rows[0])] for c in rows])
            require(r >= (11 if d == 1 else 24), d,positive,r)
    # All neutral swaps relative to the reference.
    n = L-13
    require(rank([[1+(i==j) for i in range(n)] for j in range(n)]) == n)
    print("PASS generating-list ranks")


def batches():
    labels = {}
    def put(a,b,tag):
        require(1 <= a < N and 1 <= b < N and (a,b) not in labels, a,b,tag)
        labels[a,b] = tag
    for a,b in product(range(1,N), repeat=2):
        i,j = (a+L-1)//L,(b+L-1)//L
        if i+j > 5:
            continue
        if a+b == N:
            put(a,N-b,"cut")
            continue
        if a%L and b%L:
            tag = "two"
        elif a%L:
            tag = "zero" if b == L and a <= 4 else "row"
        elif b%L:
            tag = "zero" if a == L and b <= 4 else "col"
        else:
            tag = "zero"
        if tag == "zero":
            require((a+L-2)//L+(b+L-2)//L <= 4, a,b)
        put(a,N-b,tag)
        put(N-a,b,tag)
    for k,x,y in product(range(5),range(1,L),range(1,L)):
        d,e = min(x,L-x),min(y,L-y)
        if min(d,e) >= 5:
            t = "canceled"
        elif d == e == 1 and x != y:
            t = "zero"
        elif d == e:
            t = "equal"
        elif d < e:
            t = "rows4" if d == 4 else "rows123"
        else:
            t = "cols4" if e == 4 else "cols123"
        put(k*L+x,k*L+y,t)
    c = Counter(labels.values())
    require(len(labels) == (N-1)**2)
    require(c["cut"] <= 4 and c["two"] <= 20*(L-1)**2)
    require(c["zero"] < 48 and c["equal"] <= 96)
    for key in ("row","col"):
        require(c[key] <= 20*(L-1)-8)
        require(c[key+"s4"] <= 36*(L-13))
        require(c[key+"s4"]+c[key+"s123"] <= 48*(L-13))
    print("PASS sizes",len(labels),dict(c))


if __name__ == "__main__":
    batches()
    ranks()
    maxima()

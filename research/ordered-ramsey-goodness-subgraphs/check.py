"""Small exhaustive checks. Python 3, standard library only, no solver."""
from itertools import combinations, chain
from functools import lru_cache


def connected(k, edges):
    reached = {0}
    while True:
        more = reached.union(*(set(e) for e in edges if reached.intersection(e)))
        if reached == more:
            return len(more) == k
        reached = more


def subsets(items):
    return chain.from_iterable(combinations(items, i) for i in range(len(items)+1))


def graphs(k):
    for edges in subsets(list(combinations(range(k), 2))):
        if connected(k, edges):
            yield edges


def subgraphs(k, edges):
    for vs in subsets(range(k)):
        if vs:
            pairs = [(vs.index(x), vs.index(y)) for x,y in edges if x in vs and y in vs]
            for es in subsets(pairs):
                if connected(len(vs), es):
                    yield len(vs), es


def noncrossing(edges):
    return not any(a < b < c < d for a,c in edges for b,d in edges)


def caterpillar(k, edges):
    # Generate all joins by trying each possible size and orientation of the first star.
    if k == 1:
        return not edges
    for end in range(1,k):
        incident = {(x,y) for x,y in edges if x < end}
        if any(incident == {tuple(sorted((c,i))) for i in range(end+1) if c != i}
               for c in (0,end)):
            if caterpillar(k-end, [(x-end,y-end) for x,y in edges if x >= end]):
                return True
    return False


@lru_cache(None)
def good(k, edges, n):
    # A clause is a set of host edges at least one of which must get its colour.
    N = (k-1)*(n-1)+1
    bit = {e: 1<<i for i,e in enumerate(combinations(range(N),2))}
    need_blue = [sum(bit[v[x],v[y]] for x,y in edges) for v in combinations(range(N),k)]
    need_red = [sum(bit[e] for e in combinations(v,2)) for v in combinations(range(N),n)]

    def avoiding(blue, red):
        while True:
            forced = False
            best = len(bit)+1
            var = 0
            for clauses, colour in ((need_blue,0),(need_red,1)):
                for clause in clauses:
                    if clause & (red if colour else blue):
                        continue
                    left = clause & ~(blue|red)
                    if not left:
                        return False
                    size = left.bit_count()
                    if size == 1:
                        if colour:
                            red |= left
                        else:
                            blue |= left
                        forced = True
                    elif size < best:
                        best = size
                        var = left & -left
            if not forced:
                break
        if not var:
            return True
        return avoiding(blue|var,red) or avoiding(blue,red|var)

    return not avoiding(0,0)


if __name__ == '__main__':
    print('n k connected good noncrossing noncrossing-good end-edge end-edge-good')
    for n in (3,4):
        for k in range(1,5):
            counts = [0]*6
            for g in graphs(k):
                answer = good(k,g,n)
                nc = noncrossing(g)
                end = (0,k-1) in g
                if nc:
                    assert answer == caterpillar(k,g), (n,k,g)
                if end:
                    star = any(len(g)==k-1 and all(c in e for e in g) for c in (0,k-1))
                    assert answer == star, (n,k,g)
                if answer:
                    assert all(good(m,h,n) for m,h in subgraphs(k,g)), (n,k,g)
                for i,b in enumerate((True,answer,nc,nc and answer,end,end and answer)):
                    counts[i] += b
                if answer and not nc:
                    print('crossing good',n,[(x+1,y+1) for x,y in g])
            print(n,k,*counts)


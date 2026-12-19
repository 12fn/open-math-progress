"""Different cross-check using all equation edges for a few small pairs.
Check the grid minima by elementary Boolean clause simplification. There is
no DP or designated direction of propagation for an equation in this test.
"""
from pathlib import Path
from functools import lru_cache
import csv, sys


def multisets(k,cap,low=1):
    if k==0:
        yield ()
    else:
        for x in range(low,cap//k+1):
            for rest in multisets(k-1,cap-x,x):
                yield (x,)+rest


def clauses(k,n,cs):
    out = set()
    for xs in multisets(k,n):
        values = set(xs+(sum(xs),))
        if len(values) in cs:
            out.add(sum(1 << (x-1) for x in values))
    return out


def plain(need_R,need_B):
    # Every positive clause still needs a red vertex, every negative a blue.
    while True:
        if not need_R or not need_B:
            return True
        red = blue = 0
        for e in need_R:
            if not (e & (e-1)):
                red |= e
        for e in need_B:
            if not (e & (e-1)):
                blue |= e
        if red & blue:
            return False
        if not (red | blue):
            pick = min(min(need_R),min(need_B))
            v = pick & -pick
            return (plain(need_R | {v},need_B) or
                    plain(need_R,need_B | {v}))
        need_R = {e & ~blue for e in need_R if not e & red}
        need_B = {e & ~red for e in need_B if not e & blue}
        if 0 in need_R or 0 in need_B:
            return False


def colourable(edges,n):
    if not edges: return True
    # One bit per edge. Build vertex incidence and edge-size vectors.
    width = (len(edges)+7)//8
    inc = [bytearray(width) for _ in range(n)]
    sizes = [bytearray(width) for _ in range(n+1)]
    for i,edge in enumerate(edges):
        j,rem = divmod(i,8)
        mark = 1 << rem
        sizes[edge.bit_count()][j] |= mark
        while edge:
            v = edge.bit_length()-1
            inc[v][j] |= mark
            edge ^= 1 << v
    touch = [int.from_bytes(v,'little') for v in inc]
    degree = [int.from_bytes(v,'little') for v in sizes]
    while degree and degree[-1]==0:
        degree.pop()
    all_edges = (1 << len(edges))-1

    def branch(req_R,req_B,left,free,red,blue):
        # req_R and req_B are edges still needing the respective colour.
        # left[d] contains edges with exactly d unassigned vertices.
        while True:
            if red & blue:
                return False
            assigning = red | blue
            free ^= assigning
            while assigning:
                bit = assigning & -assigning
                assigning ^= bit
                hit = touch[bit.bit_length()-1]
                if red & bit:
                    req_R &= ~hit
                else:
                    req_B &= ~hit
                left = [(a & ~hit) | (b & hit) for a,b in zip(left,left[1:]+[0])]
            if left[0] & (req_R | req_B):
                return False
            if not req_R or not req_B:
                return True
            units_R = req_R & left[1]
            units_B = req_B & left[1]
            if not (units_R | units_B):
                v = free & -free
                return (branch(req_R,req_B,left,free,v,0) or
                        branch(req_R,req_B,left,free,0,v))
            red = blue = 0
            scan = free
            while scan:
                bit = scan & -scan
                scan ^= bit
                hit = touch[bit.bit_length()-1]
                if units_R & hit: red |= bit
                if units_B & hit: blue |= bit

    return branch(all_edges,all_edges,degree,(1<<n)-1,1,0)


@lru_cache(None)
def verify(k,n,cs):
    edges = clauses(k,n,cs)
    def feasible(forbidden):
        # Vertex 1 can always be chosen red.
        if "--plain" in sys.argv[1:]:
            return plain(forbidden | {1},forbidden)
        return colourable(forbidden,n)
    prev = {mask for mask in edges if mask.bit_length()<n}
    assert feasible(prev)
    assert not feasible(edges)
    return len(edges)


def main():
    if not __debug__: raise RuntimeError('Use normal Python, assertions required')
    print('ell k mode n unique_edges')
    for n,cs in [(5,(2,3)),(9,(3,))]:
        print(2,2,'total_count_in_'+str(cs),n,verify(2,n,cs))
    rows = csv.DictReader((Path(__file__).parent/'grid.csv').read_text().splitlines())
    for r in rows:
        l,k,n = map(int,(r['ell'],r['k'],r['minimum']))
        if k>5:
            continue
        mode = r['mode']
        cs = {'exact':(l+1,), 'relaxed':tuple(range(l+1,k+2)),
              'literal':tuple(range(l,k+2))}[mode]
        print(l,k,mode,n,verify(k,n,cs),flush=True)

if __name__=='__main__':
    main()

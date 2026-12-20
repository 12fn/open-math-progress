"""Verify a labelled tree and compare the two actual sums at alpha = -4/5."""
from pathlib import Path
from collections import Counter
import sys


def require(ok, why):
    if not ok:
        raise ValueError(why)


def check(path):
    vertices = set(range(1,118))
    adj = {i:set() for i in vertices}
    rows = Path(path).read_text(encoding='ascii').splitlines()
    require(len(rows)==116, 'edge count')
    for row in rows:
        i,j = map(int,row.split())
        require(i in adj and j in adj and i!=j and j not in adj[i], 'invalid edge')
        adj[i].add(j)
        adj[j].add(i)
    unseen = vertices-{1}
    stack = [1]
    while stack:
        new = adj[stack.pop()] & unseen
        unseen -= new
        stack.extend(new)
    require(not unseen, 'disconnected')
    require(max(map(len,adj.values())) <= 4, 'degree cap')
    tree = Counter(len(adj[i])*len(adj[j]) for i in vertices for j in adj[i] if i<j)
    # For every degree product p, bracket p^(-4/5) between successive multiples
    # of 1/S, using monotonicity of the fifth power on the nonnegative reals.
    S = 10**12
    def floor(p):
        lo,hi = 0,S+1
        while hi-lo>1:
            mid = (lo+hi)//2
            if mid**5 * p**4 <= S**5:
                lo = mid
            else:
                hi = mid
        require(lo**5*p**4 <= S**5 < hi**5*p**4, 'power bounds')
        return lo
    lower = sum(k*floor(p) for p,k in tree.items())
    upper_path = 2*(floor(2)+1)+114*(floor(4)+1)
    require(lower > upper_path, 'no certified improvement')
    require(tree == {2:43, 6:42, 8:1, 12:21, 16:9}, 'unexpected edge products')
    print('PASS. The 117-vertex tree beats the path at -4/5.')


if __name__ == '__main__':
    try:
        check(sys.argv[1] if len(sys.argv)>1 else 'certificates/tree117.txt')
    except (ValueError, OSError) as exc:
        sys.exit(f'REJECT {exc}')

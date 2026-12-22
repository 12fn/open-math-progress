"""Illustrative binary split construction, independent of the asymptotic proof.
Usage: python3 construct.py q. Prints a matrix on 2q teams.
This greedy implementation need not succeed at every input.
"""
from collections import deque
import sys

def cover(vertices, taken):
    """Assign distinct right copies along unused edges by augmenting paths."""
    v = sorted(vertices)
    mate, inverse = {}, {}
    free = set(v)
    for start in v:
        queue = deque([start])
        via = {}
        while queue:
            x = queue.popleft()
            end = next((y for y in sorted(free, reverse=True) if y not in taken[x]), None)
            if end is not None:
                free.remove(end)
                via[end] = x
                break
            for y in v:
                if y not in via and y not in taken[x]:
                    via[y] = x
                    queue.append(inverse[y])
        else:
            raise ValueError("no matching (example below the sufficient threshold)")
        while True:
            x = via[end]
            prev = mate.get(x)
            mate[x], inverse[end] = end, x
            if x == start:
                break
            end = prev
    for x, y in mate.items():
        taken[x].add(y)
    return [(x, mate[x]) for x in v]

def equalize(rounds):
    """Move an alternating path from a longest to a shortest matching."""
    while True:
        big, small = max(rounds, key=len), min(rounds, key=len)
        if len(big) <= len(small)+1:
            return
        forward, back = dict(sorted(big)), {y:x for x,y in small}
        for start in sorted(forward.keys()-dict(small).keys()):
            x, take, give = start, [], []
            while x in forward:
                y = forward[x]
                take.append((x,y))
                if y not in back:
                    big.difference_update(take)
                    big.update(give)
                    small.difference_update(give)
                    small.update(take)
                    break
                x = back[y]
                give.append((x,y))
            else:
                continue
            break
        else:
            raise ValueError("missing augmenting path")

def build(q):
    labels = set(range(q))
    used = [set() for _ in labels]
    groups = [sorted(labels)]
    first, second = [], []
    def cross(U):
        return [(x,q+y) for x,y in cover(U,used)]
    def add(edges, switched, returns=None, return_switch=None):
        def orient(e, flip):
            col = [0]*(2*q)
            for x,y in e:
                home = ((x < q) != (x%q in flip)) != bool(len(first)%2)
                col[x] = y+1 if home else -y-1
                col[y] = -x-1 if home else x+1
            return col
        h = orient(edges, switched)
        b = h if returns is None else orient(returns, return_switch)
        first.append(h)
        second.append([-v for v in b])
    for level in range((q-1).bit_length()):
        children, active = [], set()
        count = 0
        for g in groups:
            cut = len(g)//2
            x,y = g[:cut],g[cut:]
            if 2*len(active) < count:
                x,y = y,x
            count += len(g)
            active.update(x)
            children.append((x,y))
        passive = labels-active
        groups = [g for pair in children for g in pair]
        D = max(map(len, groups))
        early = D*D >= q
        L = (D if early else D+1) | 1
        a,b = cross(active), cross(active)
        c,d = cross(passive), cross(passive)
        # Swap the two active cross matchings in the return half.
        add(a+c,active,b+c,set())
        rounds = [set() for _ in range(L)]
        cols = [[] for _ in range(L)]
        for u,v in children:
            x,y = sorted((u,v), key=len)
            size = len(y)
            # At large splits match the byes of the two copies directly.
            if early:
                p = dict(cover(y,used)) if len(x)<size else {z:z for z in y}
                for t in range(size):
                    for i,z in enumerate(x):
                        w = y[(i+t)%size]
                        cols[t].extend([(z,w),(q+z,q+p[w])])
                    if len(x)<size:
                        w = y[t-1]
                        cols[t].append((w,q+p[w]))
                for t in range(size,L):
                    cols[t].extend(cross(x)+cross(y))
            else:
                for t in range(size):
                    for i,z in enumerate(x):
                        w = y[(i+t)%size]
                        rounds[t].add((z,w) if z in active else (w,z))
        if not early:
            # At small splits distribute games evenly to spread idle teams.
            equalize(rounds)
            for t,r in enumerate(rounds):
                for x,y in sorted(r):
                    cols[t].extend([(x,y),(q+x,q+y)])
                cols[t].extend(cross(active-{x for x,y in r}))
                cols[t].extend(cross(passive-{y for x,y in r}))
        for col in cols:
            add(col,active)
        add(b+d,set(),a+d,active)
        add(cross(labels),set())
    while len(first) < 2*q-1:
        add(cross(labels),set())
    return zip(*(first+second))

if __name__ == '__main__':
    for row in build(int(sys.argv[1])):
        print(*row)

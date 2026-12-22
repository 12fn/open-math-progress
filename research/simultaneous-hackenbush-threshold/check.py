"""Independent exact play from edge lists. Run with python3 -I check.py."""
from fractions import Fraction as Q
from itertools import product
from math import floor, ceil

# Each edge has a fresh endpoint i+1. All examples use root 0.
def tree(parents, colors):
    assert len(parents) == len(colors)
    return tuple((u, i+1, c) for i, (u, c) in enumerate(zip(parents, colors)))

def grounded(edges):
    adj = {}
    for u, v, c in edges:
        adj.setdefault(u, []).append((v, c))
        adj.setdefault(v, []).append((u, c))
    live = []
    def visit(u, parent):
        branches = []
        for v, c in adj.get(u, ()):
            if v != parent:
                live.append((u, v, c))
                branches.append((c, visit(v, u)))
        return tuple(sorted(branches))
    key = visit(0, None)
    return key, tuple(live)

def cut(g, *removed):
    return grounded(e for e in g if e not in removed)

def moves(g, color):
    return [e for e in g if e[2] == color]

values = {}
def ordinary(key, g):
    if key not in values:
        left = [ordinary(*cut(g, e)) for e in moves(g, 'B')]
        right = [ordinary(*cut(g, e)) for e in moves(g, 'R')]
        lo, hi = max(left, default=-len(g)-1), min(right, default=len(g)+1)
        assert lo < hi
        d = 1
        while floor(lo*d)+1 >= ceil(hi*d):
            d *= 2
        a, b = floor(lo*d)+1, ceil(hi*d)-1
        values[key] = Q(max(a, min(0, b)), d)
    return values[key]

def guarantees(rows):
    # Try all pure actions, then uniform play within each class of
    # actions with identical sorted payoffs. No assumption of optimality.
    groups = {}
    for row in rows:
        yield min(row)
        groups.setdefault(tuple(sorted(row)), []).append(row)
    for group in groups.values():
        if len(group) > 1:
            yield min(sum(col) for col in zip(*group)) / len(group)

def game(matrix):
    low = max(guarantees(matrix))
    high = -max(guarantees([tuple(-x for x in col) for col in zip(*matrix)]))
    if low != high:
        raise ArithmeticError(('no matching certificates', matrix))
    return low

results = {}
def entries(g):
    return [[play(*cut(g, l, r)) for r in moves(g, 'R')] for l in moves(g, 'B')]

def play(key, g):
    if key not in results:
        blue = len(moves(g, 'B'))
        red = len(g) - blue
        if not blue or not red:
            results[key] = Q((blue > red) - (blue < red)), Q(blue-red)
        else:
            m = entries(g)
            results[key] = tuple(game([[x[i] for x in row] for row in m]) for i in (0,1))
    return results[key]

def triple(g):
    state = grounded(g)
    return ordinary(*state), *play(*state)

def fan(k, r, trunk):
    t = int(trunk)
    p = [0]*t
    for i in range(k):
        p.extend([t, len(p)+1])
    return tree(p+[t]*r, 'B'*t+'BR'*k+'R'*r)

def comb(k):
    return tree(list(range(k))+list(range(1,k+1)), 'B'*k+'R'*k)

def show(label, result):
    print(label, ' '.join(map(str, result)))

def run():
    print('Columns after label: ordinary, extended normal EV, scoring EV')
    g = fan(1, 1, True)
    assert g == ((0,1,'B'),(1,2,'B'),(2,3,'R'),(1,4,'R'))
    assert triple(g) == (Q(3,4),0,0)
    show('four edges', triple(g))
    print('ordinary Left / Right', *[[str(ordinary(*cut(g,e))) for e in moves(g,c)] for c in 'BR'])
    for i in (0,1):
        mat = [[x[i] for x in row] for row in entries(g)]
        assert mat == [[0,0],[0,1]]
        print('matrix', i, [[str(x) for x in row] for row in mat])
    for n in range(5):
        seen = set()
        counts = [0,0,0,0]
        for p in product(*(range(i) for i in range(1,n+1))):
            for colors in product('BR', repeat=n):
                graph = tree(p, colors)
                key = grounded(graph)[0]
                if key in seen:
                    continue
                seen.add(key)
                x, e, s = triple(graph)
                if x > Q(2,3):
                    counts[0] += 1
                    counts[1] += e < 1
                    counts[2] += e <= 0
                    counts[3] += s <= 0
                    if n < 4:
                        assert e == 1 and s > 0
        print('edges, trees, [above 2/3, among those EVn<1, EVn<=0, EVs<=0]', n, len(seen), counts)
    for j in range(6):
        assert triple(fan(2*j+1,j+1,True)) == (Q(3,4),0,0)
    print('fixed-value family j=0..5 OK')
    for k in range(1,8):
        assert triple(comb(k)) == (1-Q(1,2**k),0,0)
    print('combs k=1..7 OK')
    for k in range(1,9):
        x, e, s = triple(fan(k,1,True))
        assert x == (Q(3,4) if k==1 else Q(k,2))
        assert e < 1 and (e > 0) == (s > 0) == (k>=2)
    show('single trunk k=8 r=1', (x,e,s))
    for k in (2,4,16,18):
        res = triple(fan(k,k//2-1,False))
        show(f'ground fan k={k} r={k//2-1}', res)
        assert res[0] == 1
        if k == 16:
            assert res[1] > 0 > res[2]
        if k == 18:
            assert max(res[1:]) < 0
    print('cached ordinary / simultaneous trees:', len(values), len(results))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    run()

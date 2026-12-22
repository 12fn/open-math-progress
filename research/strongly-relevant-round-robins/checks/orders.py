"""Integer tests of the fixed-order construction and the adaptive reserve rule."""
from bisect import bisect_left, bisect_right, insort
from collections import Counter
from itertools import combinations
from random import Random


def balanced(vertices, games):
    # Follow maximal trails starting at odd degrees, then cycles.
    adj = {x:set() for x in vertices}
    for x,y in games:
        if x in adj and y in adj:
            adj[x].add(y)
            adj[y].add(x)
    wins = set()
    for parity in (1,0):
        for v in vertices:
            if len(adj[v])%2 != parity:
                continue
            x = v
            while adj[x]:
                y = adj[x].pop()
                adj[y].remove(x)
                wins.add((x,y))
                x = y
    assert not any(adj.values())
    return wins


def construct(n, order):
    # Grow the unplayed suffix backwards to locate the crossing times.
    deg = [0]*n
    e = n//25
    for t in reversed(range(len(order))):
        x,y = order[t]
        deg[x] += 1
        deg[y] += 1
        a,b = sorted(range(n),key=deg.__getitem__)[-2:][::-1]
        if 2*deg[a]+deg[b] > n-5 and deg[b] > e:
            deg[x] -= 1
            deg[y] -= 1
            t += 1
            break
    a,b = sorted(range(n),key=deg.__getitem__)[-2:][::-1]
    special = []
    if 2*deg[a]+deg[b] <= n-5:
        case = 'A'
    elif 50*deg[a] <= 29*n:
        case = 'B'
    else:
        case = 'C'
        while deg[a] > 29*n//50:
            x,y = order[t]
            deg[x] -= 1
            deg[y] -= 1
            t += 1
        for x,y in order[t:]:
            if a in (x,y):
                special.append(x+y-a)
                if 25*sum(deg[v] for v in special) >= 2*n:
                    break
    core = set(range(n)) - {a} - (set(special) or {b})
    prefix = order[:t]
    oriented = balanced(core, prefix)
    for x,y in order:
        if a in (x,y):
            oriented.add((x+y-a,a))
        elif not special and b in (x,y):
            oriented.add((b,x+y-b))
        elif x in special and y in special:
            oriented.add((x,y))
    start = deg[a]+1
    for v in special:
        extra = start-sum(w == v for w,l in oriented)
        opponents = [x+y-v for x,y in prefix if v in (x,y) and x+y-v in core]
        assert 0 <= extra <= len(opponents)
        oriented.update((v,u) for u in opponents[:extra])
        oriented.update((u,v) for u in opponents[extra:])
        start += deg[v]+1
    assert all(((x,y) in oriented) != ((y,x) in oriented) for x,y in prefix)
    return case, [(y,x) if (y,x) in oriented else (x,y) for x,y in order]


def replay(n, games):
    # Count intersecting intervals via the sorted lists of endpoints.
    starts, ends = [0]*n, [n-1]*n
    lo, hi = starts.copy(), ends.copy()
    count = 0
    for w,l in games:
        missing = [v for v in (w,l) if
                   bisect_right(starts,hi[v])-bisect_left(ends,lo[v]) == 1]
        count += bool(missing)
        starts.remove(lo[w])
        ends.remove(hi[l])
        lo[w] += 1
        hi[l] -= 1
        insort(starts,lo[w])
        insort(ends,hi[l])
    assert lo == hi
    return count


def reserve(n, prefix, choices):
    m = n//2
    points = Counter(w for w,l in prefix)
    initial = [points[i] for i in range(1,n)]
    hold = set()
    if n%2:
        if min(initial) >= m-1:
            hold.add(initial.index(m-1)+1)
        if max(initial) <= m:
            hold.add(initial.index(m)+1)
    todo = set(range(1,n))
    suffix = []
    for win in choices:
        s = points[0]
        urgent = {v for v in todo if initial.count(points[v]) == 1
                  and not (s <= points[v] < s+len(todo))}
        assert len(urgent) <= 1 and not urgent & hold
        v = min(urgent or todo-hold or todo)
        todo.remove(v)
        suffix.append((0,v) if win else (v,0))
        points[suffix[-1][0]] += 1
    assert replay(n,prefix+suffix) <= m-2


rng = Random(371)
cases = Counter()
for n in (150,151,174,175,199,200,201,251):
    pairs = list(combinations(range(n),2))
    rng.shuffle(pairs)
    for delay in (0,n//2,3*n//5,n-1):
        star = {(0,i) for i in range(1,delay+1)}
        for dense in (False,True):
            late = set(combinations(range(1,n//25+1),2)) if dense else set()
            order = [
                g for g in pairs if g not in star and g not in late]
            order.extend(sorted(star))
            order.extend(sorted(late))
            assert len(order) == len(pairs) and set(order) == set(pairs)
            case,games = construct(n,order)
            cases[case] += 1
            assert 25*(replay(n,games)+5) >= 13*n
    for prefix in ([(x,y) for x,y in pairs if x],
                   sorted(balanced(range(1,n),pairs)),
                   [rng.choice(((x,y),(y,x))) for x,y in pairs if x]):
        for outcomes in ([0]*(n-1), [1]*(n-1), rng.choices([0,1],k=n-1)):
            reserve(n,prefix,outcomes)
assert cases == {'A':16, 'B':16, 'C':32}
print('Fixed orders', sorted(cases.items()), 'and 72 reserve paths passed')

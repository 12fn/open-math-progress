"""Exact support computation for Theorems 1 and 2 and the two-forest test."""
import json
import sys
from fractions import Fraction


def reachable(starts, edges):
    result = set(starts)
    neighbors = {}
    for i, j in edges:
        neighbors.setdefault(i, []).append(j)
    stack = list(starts)
    while stack:
        for j in neighbors.get(stack.pop(), ()):
            if j not in result:
                result.add(j)
                stack.append(j)
    return result


def prepare(graph):
    n, starts, edges = (graph[key] for key in ("n", "support", "edges"))
    if type(n) is not int or n < 1 or not starts or not isinstance(starts, list):
        raise ValueError("expected n > 0 and a nonempty start list")
    if not all(type(i) is int and 1 <= i <= n for i in starts):
        raise ValueError("invalid support")
    if not all(all(type(v) is int for v in (i,j,a)) and
               1 <= i <= n and 0 <= j <= n and a in (0,1) for i,j,a in edges):
        raise ValueError("expected [tail, head, label] with head 0 for release")
    states = reachable(starts, [(i,j) for i,j,_ in edges]) - {0}
    if not states <= reachable([0], [(j,i) for i,j,_ in edges]):
        raise ValueError("reachable trap without release")
    edges = [(i,j,a) for i,j,a in edges if i in states and i != j]
    return sorted(states), set(starts), edges


def closed_count(states, edges, label):
    pairs = [(i,j) for i,j,a in edges if a == label]
    # A sink class equals the forward set of each of its elements.
    forward = {i: reachable([i], pairs) for i in states}
    return sum(i == min(forward[i]) and all(forward[j] == forward[i] for j in forward[i])
               for i in states)


def evaluate(states, starts, edges, x):
    n = len(states)
    pos = {s:i for i,s in enumerate(states)}
    rows = [[Fraction(0)]*n + [Fraction(i == j) for j in range(n)] for i in range(n)]
    for s,d,a in edges:
        i = pos[s]
        rows[i][i] += x**a
        if d:
            rows[i][pos[d]] -= x**a
    det = Fraction(1)
    for j in range(n):
        # All leading principal minors are positive by killing on leaving a prefix.
        pivot = rows[j][j]
        if pivot <= 0:
            raise ArithmeticError("bad pivot")
        det *= pivot
        rows[j] = [y/pivot for y in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                v = rows[i][j]
                rows[i] = [y-v*z for y,z in zip(rows[i],rows[j])]
    adj = [[det*y for y in row[n:]] for row in rows]
    u = [sum(adj[pos[i]][j] for i in starts) for j in range(n)]
    return det, sum(u), sum(y*sum(row) for y,row in zip(u,adj))


def interpolate(values):
    # Newton forward differences at x = 1, 2, ...
    values = list(values)
    coeff = [Fraction(0)]*len(values)
    basis = [Fraction(1)]
    for k in range(1, len(values)+1):
        for j,y in enumerate(basis):
            coeff[j] += y*values[0]
        values = [b-a for a,b in zip(values,values[1:])]
        basis = [(u-k*v)/k for u,v in zip([Fraction(0)]+basis, basis+[Fraction(0)])]
    if any(z < 0 or z.denominator != 1 for z in coeff):
        raise ArithmeticError("invalid polynomial")
    while len(coeff) > 1 and not coeff[-1]:
        coeff.pop()
    return list(map(int, coeff))


def solve(graph):
    states, starts, edges = prepare(graph)
    n = len(states)
    samples = [evaluate(states, starts, edges, x) for x in range(1, 2*n+2)]
    polys = [interpolate(column) for column in zip(*samples)]
    degrees = [[i for i,c in enumerate(poly) if c] for poly in polys]
    counts = [closed_count(states, edges, a) for a in (0,1)]
    single = len(degrees[0]) == 1
    d = degrees[0][0]
    mean = sorted(d-i for i in degrees[1]) if single else None
    second = sorted(2*d-i for i in degrees[2]) if single else None
    mm = single and set(mean) <= {0,1}
    joint = sum(counts) == n
    if joint != (mm and set(second) <= {0,1,2}):
        raise ArithmeticError("component and two-forest tests disagree")
    return dict(states=states, counts=counts, trees=polys[0], visible=polys[1],
                pairs=polys[2], mean_t=mean, second_t=second,
                robust_mean=mm, both_positive=(mean == [0,1]), joint=joint)


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf8") as src:
        print(json.dumps(solve(json.load(src)), indent=2))


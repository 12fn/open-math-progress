"""Check decide.py output independently, by integer minors at a large radix."""
import json
import sys
from fractions import Fraction


def determinant(table):
    # Fraction-free elimination, including general (nonprincipal) minors.
    if not table:
        return 1
    a = [row[:] for row in table]
    n = len(a)
    sign, last = 1, 1
    for j in range(n-1):
        r = next((i for i in range(j,n) if a[i][j]), None)
        if r is None:
            return 0
        if r != j:
            sign = -sign
            a[j],a[r] = a[r],a[j]
        t = a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k], rem = divmod(t*a[i][k]-a[i][j]*a[j][k], last)
                if rem:
                    raise ArithmeticError("nonexact minor division")
        last = t
    return sign*a[-1][-1]


def nullity(table):
    # Rank by incremental rational row reduction.
    pivots = {}
    for row in table:
        v = list(map(Fraction, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [y/v[j] for y in v]
                break
            v = [x-v[j]*y for x,y in zip(v,pivots[j])]
    return len(table)-len(pivots)


def verify(graph, cert):
    # The graph is the trusted problem input. Edges are numbered from 1, with sink 0.
    starts = set(graph["support"])
    transitions = graph["edges"]
    if not starts or not all(1 <= j <= graph["n"] for j in starts):
        raise ValueError("bad input")
    live = starts.copy()
    change = True
    while change:
        updated = live | {j for i,j,a in transitions if i in live and j}
        change = updated != live
        live = updated
    states = sorted(live)
    n = len(states)
    tables = [[[sum((int(i == j) - int(k == j)) for s,k,b in transitions
                    if s == i and b == a) for j in states] for i in states] for a in (0,1)]
    counts = list(map(nullity,tables))
    # Each coefficient is at most n^3 times (1 + number of edges)^(2n).
    base = (1+n+len(transitions))**(2*n+4)
    mat = [[a + base*b for a,b in zip(u,v)] for u,v in zip(*tables)]
    d = determinant(mat)
    if d <= 0:
        raise ValueError("no finite turnover")
    adj = [[(-1)**(i+j)*determinant([row[:i]+row[i+1:] for k,row in enumerate(mat)
                                    if k != j]) for j in range(n)] for i in range(n)]
    first = sum(sum(adj[i]) for i,s in enumerate(states) if s in starts)
    twice = sum(adj[i][j]*adj[j][k] for i,s in enumerate(states) if s in starts
                for j in range(n) for k in range(n))
    def unpack(value):
        if value <= 0:
            raise ValueError("nonpositive sum")
        digits = []
        while value:
            value,c = divmod(value,base)
            digits.append(c)
        return digits
    trees, visible, pairs = map(unpack,(d,first,twice))
    mean = second = None
    if sum(c != 0 for c in trees) == 1:
        r = len(trees)-1
        mean = [r-i for i in reversed(range(len(visible))) if visible[i]]
        second = [2*r-i for i in reversed(range(len(pairs))) if pairs[i]]
    valid = mean in ([0],[1],[0,1])
    joint = valid and min(second) >= 0 and max(second) <= 2
    if joint != (sum(counts) == n):
        raise ArithmeticError("rank check disagrees")
    expected = dict(states=states, counts=counts, trees=trees, visible=visible, pairs=pairs,
                    mean_t=mean, second_t=second, robust_mean=valid,
                    both_positive=(mean == [0,1]), joint=joint)
    if json.dumps(cert,sort_keys=True) != json.dumps(expected,sort_keys=True):
        raise ValueError("certificate mismatch")


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf8") as source, open(sys.argv[2], encoding="utf8") as data:
        verify(json.load(source),json.load(data))
    print("verified")


"""Check a list of edges and remainder blocks against the paper definitions."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys

def require(condition, message):
    if not condition:
        raise ValueError(message)

def verify(path, order):
    lines = Path(path).read_text().splitlines()
    points = set(range(order))
    require(order in (28,34) and lines[0] == str(order), "wrong order")
    m = order*3//2
    require(len(lines) == 1+m+order*(order-10)//12, "wrong number of lines")
    edges, extra = [], []
    for i,line in enumerate(lines[1:]):
        row = list(map(int,line.split()))
        block = frozenset(row)
        require(len(row) == len(block) == (2 if i < m else 4) and block <= points,
                f"bad row {i+2}")
        (edges if i < m else extra).append(block)
    require(len(set(edges)) == m, "repeated edge")
    adj = {x: {y for y in points if {x,y} in edges} for x in points}
    for x in points:
        require(len(adj[x]) == 3, f"bad degree at {x}")
    for x,y in combinations(points,2):
        common = adj[x] & adj[y]
        require(len(common) <= (0 if y in adj[x] else 1), f"short cycle at {x},{y}")
    reached = {0}
    for _ in points:
        reached |= set().union(*(adj[x] for x in reached))
    require(reached == points, "disconnected")
    blocks = [frozenset(adj[x] | {x}) for x in points] + extra
    require(len(set(blocks)) == len(blocks), "repeated block")
    for x in points:
        require(sum(x in b for b in blocks) == (order+2)//3, f"replication at {x}")
    histogram = Counter()
    for pair in map(frozenset, combinations(points,2)):
        times = sum(pair <= b for b in blocks)
        require(times == 1+(pair in edges), f"multiplicity at {sorted(pair)}")
        histogram[times] += 1
    if order == 34:
        generators = Path('proof.md').read_text().split('```orbits\n')[1].split('```')[0]
        lines = Path('proof.md').read_text().split('~~~counts\n')[1].split('~~~')[0]
        centres = [adj[x] | {x} for x in range(0,34,4)]
        labels = Path('proof.md').read_text().split('in order of centre, are')[1].split('Thus the graph')[0]
        require(list(map(int, labels.split())) == [i for b in centres for i in sorted(b)],
                "neighbourhoods disagree with proof")
        table = []
        for i in range(9):
            row = [str(i)] + ['-']*i
            for j in range(i,9):
                stop = 2 if j==8 else (3 if i==j else 4)
                row.append(''.join(str(sum({4*i,4*j+t} <= b for b in blocks[:34]))
                                   for t in range(int(i==j),stop)))
            table.append(' '.join(row))
        require(table == lines.splitlines(), "count table disagrees with proof")
        expanded = set()
        for line in generators.splitlines():
            if not line.strip():
                continue
            base = set(map(int, line.split()))
            for _ in range(4):
                expanded.add(frozenset(base))
                base = {x//4*4+(x+1)%4 if x<32 else 65-x for x in base}
        require(expanded == set(edges+extra), "orbit expansion disagrees with proof")
    return f"{order} points, connected, {len(blocks)} blocks, {histogram[1]} pairs once, {histogram[2]} twice"

if __name__ == '__main__':
    print(verify(sys.argv[1],int(sys.argv[2])))

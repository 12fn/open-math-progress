"""Direct SAT encoding of 'G_q has a locating colouring with exactly k (nonempty) classes'.
Distances computed from definitions: d=0 own, 1 neighbour in class, 2 same-side vertex in class, else 3
(diameter 3; any two same-side vertices at distance 2 -- asserted from the graph by BFS below).
Usage: python3 sat_locating.py q k [--nl]   -> writes cnf, runs cadical, decodes & re-checks a model."""
import sys, subprocess, itertools, os
from collections import deque
from fastplane import build
from plane import graph, is_locating, is_NL
CADICAL = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
q, k = int(sys.argv[1]), int(sys.argv[2]); NL = '--nl' in sys.argv
P2L, L2P = build(q); n = len(P2L); adj = graph(P2L, L2P); N = 2 * n
# verify distance structure by BFS
for s in range(N):
    d = [-1]*N; d[s] = 0; dq = deque([s])
    while dq:
        v = dq.popleft()
        for w in adj[v]:
            if d[w] < 0: d[w] = d[v]+1; dq.append(w)
    for v in range(N):
        same = (v < n) == (s < n)
        exp = 0 if v == s else (2 if same else (1 if v in adj[s] else 3))
        assert d[v] == exp
nv = 0
def new():
    global nv; nv += 1; return nv
cl = []
x = [[new() for c in range(k)] for v in range(N)]
for v in range(N):
    cl.append(x[v][:])
    for a, b in itertools.combinations(range(k), 2): cl.append([-x[v][a], -x[v][b]])
for v in range(N):
    for w in adj[v]:
        if v < w:
            for c in range(k): cl.append([-x[v][c], -x[w][c]])
for c in range(k): cl.append([x[v][c] for v in range(N)])
# symmetry breaking: point 0 colour 0, its first line colour 1 (colour renaming only)
cl.append([x[0][0]]); cl.append([x[n + P2L[0][0]][1]])
def OR_def(lits):
    y = new()
    cl.append([-y] + lits)
    for l in lits: cl.append([y, -l])
    return y
side = lambda v: v < n
sidev = [list(range(n)), list(range(n, N))]
a = [[OR_def([x[w][c] for w in adj[v]]) for c in range(k)] for v in range(N)]
if not NL:
    # b[v][c]: some vertex of class c (other than v) on v's side, or a neighbour in class c  (d<=2)
    # same-side presence s[side][c] excluding v: use cnt via "exists other": OR over side minus v
    # implement as: b = a OR exists w on same side, w != v, x[w][c]
    b = [[None]*k for _ in range(N)]
    for v in range(N):
        S = sidev[0] if v < n else sidev[1]
        for c in range(k):
            b[v][c] = OR_def([a[v][c]] + [x[w][c] for w in S if w != v])
for u in range(N):
    for v in range(u+1, N):
        if NL and False: pass
        for c0 in range(k):
            diffs = []
            for c in range(k):
                if c == c0: continue
                e = new(); cl.append([-e, a[u][c], a[v][c]]); cl.append([-e, -a[u][c], -a[v][c]]); diffs.append(e)
                if not NL:
                    e2 = new(); cl.append([-e2, b[u][c], b[v][c]]); cl.append([-e2, -b[u][c], -b[v][c]]); diffs.append(e2)
            cl.append([-x[u][c0], -x[v][c0]] + diffs)
fn = 'sat_q%d_k%d%s.cnf' % (q, k, '_nl' if NL else '')
with open(fn, 'w') as f:
    f.write('p cnf %d %d\n' % (nv, len(cl)))
    for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
r = subprocess.run([CADICAL, '-q', fn], capture_output=True, text=True)
out = r.stdout
status = 'SAT' if 's SATISFIABLE' in out else ('UNSAT' if 's UNSATISFIABLE' in out else 'UNKNOWN')
msg = 'q=%d k=%d mode=%s vars=%d clauses=%d -> %s' % (q, k, 'NL' if NL else 'locating', nv, len(cl), status)
if status == 'SAT':
    vals = set()
    for line in out.split('\n'):
        if line.startswith('v'): vals |= {int(t) for t in line.split()[1:] if int(t) > 0}
    col = [next(c for c in range(k) if x[v][c] in vals) for v in range(N)]
    msg += ' | model re-check locating=%s NL=%s colours=%d' % (is_locating(adj, col)[0], is_NL(adj, col)[0], len(set(col)))
os.remove(fn)
print(msg, flush=True)

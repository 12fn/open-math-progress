"""Second SAT encoding, using the distance structure of G (verified by BFS) at class level:
for u,v of colour c0 and c != c0:  d(u,c) = 1 if hit, else 2 if class c meets u's side, else 3.
So same-side pairs differ iff hit-sets differ; a point p and a line l differ iff hit-sets differ
or some c (!= c0) missed by both is one-sided (has points xor has lines).  Exactly k nonempty classes.
Usage: python3 sat_locating2.py q k"""
import sys, subprocess, itertools, os
from collections import deque
from fastplane import build
from plane import graph, is_locating, is_NL
CADICAL = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/cadical')
q, k = int(sys.argv[1]), int(sys.argv[2])
P2L, L2P = build(q); n = len(P2L); adj = graph(P2L, L2P); N = 2*n
for s in range(N):
    d = [-1]*N; d[s] = 0; dq = deque([s])
    while dq:
        v = dq.popleft()
        for w in adj[v]:
            if d[w] < 0: d[w] = d[v]+1; dq.append(w)
    assert all(d[v] == (0 if v == s else (2 if (v < n) == (s < n) else (1 if v in adj[s] else 3))) for v in range(N))
nv = 0
def new():
    global nv; nv += 1; return nv
cl = []
x = [[new() for c in range(k)] for v in range(N)]
for v in range(N):
    cl.append(x[v][:])
    for a, b in itertools.combinations(range(k), 2): cl.append([-x[v][a], -x[v][b]])
for v in range(n):
    for w in adj[v]:
        for c in range(k): cl.append([-x[v][c], -x[w][c]])
for c in range(k): cl.append([x[v][c] for v in range(N)])
cl.append([x[0][0]]); cl.append([x[n + P2L[0][0]][1]])
def OR_def(lits):
    y = new(); cl.append([-y] + lits)
    for l in lits: cl.append([y, -l])
    return y
a = [[OR_def([x[w][c] for w in adj[v]]) for c in range(k)] for v in range(N)]
hasP = [OR_def([x[v][c] for v in range(n)]) for c in range(k)]
hasL = [OR_def([x[v][c] for v in range(n, N)]) for c in range(k)]
pure = []
for c in range(k):
    y = new()  # y -> hasP xor hasL
    cl.append([-y, hasP[c], hasL[c]]); cl.append([-y, -hasP[c], -hasL[c]]); pure.append(y)
for u in range(N):
    for v in range(u+1, N):
        cross = (u < n) != (v < n)
        if cross and v in adj[u]: continue  # adjacent => different colours already
        for c0 in range(k):
            diffs = []
            for c in range(k):
                if c == c0: continue
                e = new(); cl.append([-e, a[u][c], a[v][c]]); cl.append([-e, -a[u][c], -a[v][c]]); diffs.append(e)
                if cross:
                    f = new(); cl.append([-f, -a[u][c]]); cl.append([-f, -a[v][c]]); cl.append([-f, pure[c]]); diffs.append(f)
            cl.append([-x[u][c0], -x[v][c0]] + diffs)
fn = 'sat2_q%d_k%d.cnf' % (q, k)
with open(fn, 'w') as fh:
    fh.write('p cnf %d %d\n' % (nv, len(cl)))
    for c in cl: fh.write(' '.join(map(str, c)) + ' 0\n')
r = subprocess.run([CADICAL, '-q', fn], capture_output=True, text=True)
out = r.stdout
status = 'SAT' if 's SATISFIABLE' in out else ('UNSAT' if 's UNSATISFIABLE' in out else 'UNKNOWN')
msg = 'enc2 q=%d k=%d vars=%d clauses=%d -> %s' % (q, k, nv, len(cl), status)
if status == 'SAT':
    vals = set()
    for line in out.split('\n'):
        if line.startswith('v'): vals |= {int(t) for t in line.split()[1:] if int(t) > 0}
    col = [next(c for c in range(k) if x[v][c] in vals) for v in range(N)]
    msg += ' | model re-check locating=%s NL=%s colours=%d' % (is_locating(adj, col)[0], is_NL(adj, col)[0], len(set(col)))
os.remove(fn)
print(msg, flush=True)

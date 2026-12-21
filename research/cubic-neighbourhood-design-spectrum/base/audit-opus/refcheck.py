"""Independent referee checker for a cubic neighbourhood design certificate.
Definition (as stated in proof.md, paraphrasing Forbes-Rutherford 2409.10159v2):
 G simple cubic graph on n points; blocks = the n closed neighbourhoods N[x] (size 4)
 plus extra 4-sets; every point has constant replication r; a pair occurs exactly
 twice if it is an edge of G and exactly once otherwise.
Reads: line1 n, then 3n/2 edge lines, then the rest as 4-sets (count not assumed)."""
import sys
from collections import deque

def check(text, n_expected=34, verbose=False):
    try:
        return _check(text, n_expected)
    except Exception as ex:
        return [f"exception {ex!r}"], {}, None, None

def _check(text, n_expected=34):
    errs = []
    toks = [l.split() for l in text.strip().split("\n")]
    n = int(toks[0][0]);
    if len(toks[0]) != 1 or n != n_expected: return ["header"], {}, None, None
    rows = [list(map(int, t)) for t in toks[1:]]
    m = 3 * n // 2
    if 3 * n % 2: errs.append("odd n")
    E, X = rows[:m], rows[m:]
    adj = [set() for _ in range(n)]
    for e in E:
        if len(e) != 2 or e[0] == e[1] or not all(0 <= v < n for v in e):
            errs.append(f"bad edge {e}"); continue
        a, b = e
        if b in adj[a]: errs.append(f"dup edge {e}")
        adj[a].add(b); adj[b].add(a)
    if any(len(adj[v]) != 3 for v in range(n)): errs.append("not cubic")
    # girth via BFS from every vertex
    g = 10**9
    for s in range(n):
        dist = [-1]*n; par = [-1]*n; dist[s] = 0; q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[w] < 0: dist[w] = dist[u]+1; par[w] = u; q.append(w)
                elif par[u] != w: g = min(g, dist[u]+dist[w]+1)
    # connectivity
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen: seen.add(w); st.append(w)
    connected = len(seen) == n
    blocks = []
    for v in range(n): blocks.append(tuple(sorted(adj[v] | {v})))
    for x in X:
        if len(x) != 4 or len(set(x)) != 4 or not all(0 <= v < n for v in x):
            errs.append(f"bad block {x}")
        blocks.append(tuple(sorted(x)))
    if any(len(set(b)) != 4 for b in blocks): errs.append("block size != 4")
    if len(set(blocks)) != len(blocks): errs.append("repeated block")
    # replication
    rep = [0]*n
    for b in blocks:
        for v in b: rep[v] += 1
    if len(set(rep)) != 1: errs.append(f"non-constant replication {sorted(set(rep))}")
    # pair multiplicities: full matrix
    M = [[0]*n for _ in range(n)]
    for b in blocks:
        for i in b:
            for j in b:
                if i != j: M[i][j] += 1
    bad = [(i, j, M[i][j]) for i in range(n) for j in range(i+1, n)
           if M[i][j] != (2 if j in adj[i] else 1)]
    if bad: errs.append(f"{len(bad)} bad pairs e.g. {bad[:3]}")
    info = dict(n=n, edges=len(E), extra=len(X), blocks=len(blocks), girth=g,
                connected=connected, rep=sorted(set(rep)))
    return errs, info, adj, blocks

def perm_s(x):
    return x//4*4 + (x+1) % 4 if x < 32 else 65 - x

if __name__ == "__main__":
    text = open(sys.argv[1]).read()
    errs, info, adj, blocks = check(text)
    print(info)
    # automorphism claim
    S = set(blocks); img = {tuple(sorted(perm_s(v) for v in b)) for b in blocks}
    p = list(range(34)); order = 1
    q = [perm_s(v) for v in p]
    while q != p:
        q = [perm_s(v) for v in q]; order += 1
    print("s preserves blocks:", img == S, " order of s:", order,
          " s preserves edges:", all(perm_s(b) in adj[perm_s(a)] for a in range(34) for b in adj[a]))
    print("ERRORS:" if errs else "PASS", errs)
    sys.exit(1 if errs else 0)

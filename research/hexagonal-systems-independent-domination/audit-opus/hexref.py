# Independent referee code for the hexagon gamma/i claim. Written from scratch.
import sys, itertools, json, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
import networkx as nx
from networkx.algorithms import isomorphism

D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

def graph_of(cells):
    """cells: list of axial centers. vertices = 3*center + d_{j-1}+d_j (integer, thirds)."""
    G = nx.Graph()
    for (q,r) in cells:
        cs = []
        for j in range(6):
            a = D[(j-1)%6]; b = D[j]
            cs.append((3*q+a[0]+b[0], 3*r+a[1]+b[1]))
        for j in range(6):
            G.add_edge(cs[j], cs[(j+1)%6])
    return G

def cell_adj(cells):
    s = set(cells); E = []
    for i,c in enumerate(cells):
        for d in D:
            n = (c[0]+d[0], c[1]+d[1])
            if n in s:
                j = cells.index(n)
                if i < j: E.append((i,j))
    return E

def is_cata(cells):
    E = cell_adj(cells)
    T = nx.Graph(); T.add_nodes_from(range(len(cells))); T.add_edges_from(E)
    return nx.is_tree(T)

# 12 lattice symmetries on axial coords: rotation (q,r)->(-r,q+r), reflection (q,r)->(r,q)
def rot(p): return (-p[1], p[0]+p[1])
def refl(p): return (p[1], p[0])
def syms():
    out = []
    for f in (lambda p:p, refl):
        for k in range(6):
            def g(p, f=f, k=k):
                p = f(p)
                for _ in range(k): p = rot(p)
                return p
            out.append(g)
    return out
SY = syms()

def canon(cells):
    best = None
    for g in SY:
        im = [g(c) for c in cells]
        mq = min(im)  # lexicographic min, translate it to origin
        t = tuple(sorted((x-mq[0], y-mq[1]) for x,y in im))
        if best is None or t < best: best = t
    return best

def enumerate_cata(nmax):
    levels = {1: {canon([(0,0)])}}
    for n in range(2, nmax+1):
        nxt = set()
        for shape in levels[n-1]:
            s = set(shape)
            for c in shape:
                for d in D:
                    m = (c[0]+d[0], c[1]+d[1])
                    if m in s: continue
                    new = list(shape)+[m]
                    if is_cata(new):
                        nxt.add(canon(new))
        levels[n] = nxt
    return levels

def solve(G, independent):
    V = list(G.nodes()); idx = {v:i for i,v in enumerate(V)}; n = len(V)
    A = np.zeros((n,n))
    for v in V:
        A[idx[v], idx[v]] = 1
        for u in G[v]: A[idx[v], idx[u]] = 1
    cons = [LinearConstraint(A, lb=np.ones(n), ub=np.inf)]
    if independent:
        E = list(G.edges()); B = np.zeros((len(E), n))
        for k,(u,v) in enumerate(E): B[k,idx[u]] = 1; B[k,idx[v]] = 1
        cons.append(LinearConstraint(B, lb=-np.inf, ub=np.ones(len(E))))
    res = milp(np.ones(n), constraints=cons, integrality=np.ones(n), bounds=Bounds(0,1))
    assert res.status == 0, res
    return int(round(res.fun)), [V[i] for i in range(n) if res.x[i] > 0.5]

# exact pure-python bitmask search (no LP), used as a second solver on K
def exact_bits(G, independent):
    V = sorted(G.nodes()); idx = {v:i for i,v in enumerate(V)}; n = len(V)
    N = [0]*n; Nopen = [0]*n
    for v in V:
        i = idx[v]; N[i] = 1<<i
        for u in G[v]: N[i] |= 1<<idx[u]; Nopen[i] |= 1<<idx[u]
    full = (1<<n)-1
    def dfs(cov, forb, k):
        if cov == full: return True
        if k == 0: return False
        unc = full & ~cov
        u = (unc & -unc).bit_length()-1
        # u must be covered by some w in N[u], w not forbidden
        cand = N[u] & ~forb
        while cand:
            w = (cand & -cand).bit_length()-1; cand &= cand-1
            nf = forb | (Nopen[w] | (1<<w) if independent else (1<<w))
            if dfs(cov | N[w], nf, k-1): return True
        return False
    k = 0
    while not dfs(0, 0, k): k += 1
    return k

def is_dom(G, S):
    S = set(S); return all(v in S or any(u in S for u in G[v]) for v in G)
def is_ind(G, S):
    S = set(S); return all(not (u in S and v in S) for u,v in G.edges())

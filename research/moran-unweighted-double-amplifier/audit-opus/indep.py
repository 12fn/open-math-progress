#!/usr/bin/env python3
"""Independent audit computation (written from scratch, does not import or read
the authors' solver/checker). Discrete-time Moran chains, Bd and dB, uniform
single mutant.

rho'(1) = sum_t E_0[ g(X_t) ],  g(x) = d/ds E_s[pi.X_1 - pi.x | X_0=x] at s=0,
where pi = neutral fixation probabilities (pi.x is the neutral martingale).
g is quadratic: g = sum_{i!=j} a_ij x_i (1-x_j).  The time-sum of E[x_i(1-x_j)]
is obtained from the neutral pair recursion Y_{t+1} = M Y_t.
"""
import itertools, sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
import networkx as nx


def witness():
    G = nx.Graph()
    G.add_edge(0, 1)
    nx.add_path(G, [0] + list(range(2, 63)))
    nx.add_path(G, [0] + list(range(65, 126)))
    for t in [(62, 63, 64), (125, 126, 127)]:
        G.add_edges_from(itertools.combinations(t, 2))
    return G


def neutral_probs(adj, deg, n, rule):
    """p[(v,u)] = prob that v is replaced by a copy of u in one step at s=0."""
    P = {}
    for v in range(n):
        for u in adj[v]:
            P[(v, u)] = 1.0 / (n * deg[u]) if rule == "Bd" else 1.0 / (n * deg[v])
    return P


def step_probs(adj, deg, n, rule, x, s):
    """exact one-step event probabilities at fitness r=1+s in state x."""
    f = 1.0 + s * np.asarray(x, dtype=complex if np.iscomplexobj(s) else float)
    P = {}
    if rule == "Bd":
        tot = f.sum()
        for u in range(n):
            for v in adj[u]:
                P[(v, u)] = f[u] / tot / deg[u]
    else:
        for v in range(n):
            loc = sum(f[u] for u in adj[v])
            for u in adj[v]:
                P[(v, u)] = (1.0 / n) * f[u] / loc
    return P


def reproductive(adj, deg, n, rule):
    # coefficient of x_k in neutral drift of pi.x must vanish:
    # sum_v p(v<-k) pi_v - pi_k sum_u p(k<-u) = 0
    P = neutral_probs(adj, deg, n, rule)
    A = np.zeros((n, n))
    for (v, u), p in P.items():
        A[u, v] += p      # x_u copied into v gains pi_v
        A[v, v] -= p      # v loses its own value
    # solve A pi = 0 with sum pi = 1
    Aa = np.vstack([A, np.ones(n)])
    b = np.zeros(n + 1); b[-1] = 1
    pi, *_ = np.linalg.lstsq(Aa, b, rcond=None)
    assert np.abs(A @ pi).max() < 1e-12
    return pi


def source(adj, deg, n, rule, pi):
    """a_ij (ordered, i mutant, j resident) from my own derivation."""
    a = {}
    if rule == "Bd":
        # g = (1/n) sum_u x_u sum_{v~u} (x_u - x_v) pi_v / d_u
        for u in range(n):
            for v in adj[u]:
                a[(u, v)] = a.get((u, v), 0) + pi[v] / (n * deg[u])
    else:
        # g = (1/n) sum_v pi_v p_v (1-p_v),  p_v(1-p_v)=d_v^-2 sum_{u,w~v} x_u(1-x_w)
        for v in range(n):
            for u in adj[v]:
                for w in adj[v]:
                    if u != w:
                        a[(u, w)] = a.get((u, w), 0) + pi[v] / (n * deg[v] ** 2)
    return a


def g_numeric(adj, deg, n, rule, pi, x, h=1e-20):
    """complex-step derivative of expected one-step change of pi.x."""
    P = step_probs(adj, deg, n, rule, x, 1j * h)
    tot = 0
    for (v, u), p in P.items():
        tot += p * (x[u] - x[v]) * pi[v]
    return (tot.imag) / h


def pair_system(adj, n, P):
    idx = {}
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for k, pr in enumerate(pairs):
        idx[pr] = k
    out = [[] for _ in range(n)]   # events by target v
    for (v, u), p in P.items():
        out[v].append((u, p))
    rows, cols, vals = [], [], []
    for k, (i, j) in enumerate(pairs):
        stay = 1.0
        for v in (i, j):
            for u, p in out[v]:
                stay -= p
                ni, nj = (u, j) if v == i else (i, u)
                if ni != nj:
                    rows.append(k); cols.append(idx[(ni, nj)]); vals.append(p)
        rows.append(k); cols.append(k); vals.append(stay)
    M = sp.csr_matrix((vals, (rows, cols)), shape=(len(pairs), len(pairs)))
    return pairs, idx, M


def derivative(G, rule, return_all=False):
    n = G.number_of_nodes()
    adj = [sorted(G[v]) for v in range(n)]
    deg = [len(a) for a in adj]
    pi = reproductive(adj, deg, n, rule)
    a = source(adj, deg, n, rule, pi)
    P = neutral_probs(adj, deg, n, rule)
    pairs, idx, M = pair_system(adj, n, P)
    I = sp.identity(len(pairs), format="csr")
    avec = np.zeros(len(pairs))
    for pr, val in a.items():
        avec[idx[pr]] += val
    # c = (I-M)^{-T} a : u1(x) = sum c_ab x_a(1-x_b)  (first-order correction)
    c = spla.spsolve((I - M).T.tocsc(), avec)
    rho1 = c.sum() / n         # uniform singleton average of sum_ab c_ab X_ab
    if return_all:
        return rho1, dict(pi=pi, a=a, c=c, pairs=pairs, idx=idx, adj=adj, deg=deg)
    return rho1


def brute(G, rule, s):
    """exact uniform-seed fixation probability by 2^n linear system."""
    n = G.number_of_nodes()
    adj = [sorted(G[v]) for v in range(n)]
    deg = [len(a) for a in adj]
    N = 1 << n
    rows, cols, vals = [], [], []
    b = np.zeros(N)
    for m in range(N):
        rows.append(m); cols.append(m); vals.append(1.0)
        if m == 0 or m == N - 1:
            if m == N - 1:
                b[m] = 1
            continue
        x = [(m >> k) & 1 for k in range(n)]
        P = step_probs(adj, deg, n, rule, x, s)
        for (v, u), p in P.items():
            m2 = (m | (1 << v)) if x[u] else (m & ~(1 << v))
            rows.append(m); cols.append(m2); vals.append(-p)
    A = sp.csr_matrix((vals, (rows, cols)), shape=(N, N))
    phi = spla.spsolve(A.tocsc(), b)
    return np.mean([phi[1 << k] for k in range(n)]), phi


if __name__ == "__main__":
    pass

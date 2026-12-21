#!/usr/bin/env python3
"""(a) Brute-force test of the authors' quadratic-barrier lemma on small graphs
(the lemma, not just the certificate, is what makes the radius rigorous).
(b) Independent exact re-check of cert/H.txt against the witness with my own
code (vectorised exact integer arithmetic; numpy object/int64 carefully).
(c) Endpoint margin and the maximal radius the certificate supports."""
import itertools, random
from fractions import Fraction as Fr
import numpy as np, networkx as nx
from indep import witness, brute

def rates(G, rule):
    n = G.number_of_nodes(); d = [G.degree(v) for v in range(n)]
    q = np.zeros((n, n))
    for v in range(n):
        for u in G[v]:
            q[v, u] = 6 / d[u] if rule == "Bd" else 6 / d[v]
    w = np.array([6 / d[v] if rule == "Bd" else d[v] for v in range(n)], float)
    return q, w, d

def source(q, w, rule):
    if rule == "Bd":
        return (w[:, None] * q).T          # a_ij = w_j q_ji
    return (q.T * w) @ q / 6               # a_ij = sum_k w_k q_ki q_kj / 6

def e_matrix(q, h, a):
    t = q.sum(1)
    # e_ij = a_ij + sum_k q_ki h_kj + sum_k q_kj h_ik - (t_i+t_j) h_ij
    e = a + q.T @ h + h @ q - (t[:, None] + t[None, :]) * h
    np.fill_diagonal(e, 0)
    return e

def solve_h(q, a, slack):
    """solve e_ij = slack (off-diagonal) for h, sym, zero diagonal."""
    n = len(q); t = q.sum(1)
    idx = [(i, j) for i in range(n) for j in range(n) if i != j]
    pos = {p: k for k, p in enumerate(idx)}
    A = np.zeros((len(idx), len(idx))); b = np.zeros(len(idx))
    for k, (i, j) in enumerate(idx):
        A[k, k] -= t[i] + t[j]
        for kk in range(n):
            if q[kk, i] and kk != j: A[k, pos[(kk, j)]] += q[kk, i]
            if q[kk, j] and kk != i: A[k, pos[(i, kk)]] += q[kk, j]
        b[k] = slack - a[i, j]
    x = np.linalg.solve(A, b)
    h = np.zeros((n, n))
    for k, (i, j) in enumerate(idx): h[i, j] = x[k]
    return h

def lemma_test():
    random.seed(7)
    graphs = [nx.path_graph(6), nx.star_graph(5), nx.lollipop_graph(4, 3)]
    while len(graphs) < 6:
        g = nx.gnp_random_graph(8, 0.35, seed=random.randrange(10**6))
        if nx.is_connected(g): graphs.append(g)
    worst = 0.0
    for g in graphs:
        n = g.number_of_nodes(); N = 1 << n
        for rule in ("Bd", "dB"):
            q, w, d = rates(g, rule); W = w.sum(); a = source(q, w, rule)
            for slack, kind in ((1e-3, "lower"), (-1e-3, "upper")):
                h = solve_h(q, a, slack)
                e = e_matrix(q, h, a)
                assert (e[~np.eye(n, dtype=bool)] * np.sign(slack) > 0).all()
                assert np.allclose(h, h.T) and (h >= -1e-12).all()
                B = max(h[v].sum() / w[v] for v in range(n))
                for s in (0.01, 0.05, 0.2, 0.5 / B if kind == "upper" else 1.0):
                    _, phi = brute(g, rule, s)
                    for m in range(1, N - 1):
                        x = np.array([(m >> k) & 1 for k in range(n)], float)
                        F = w @ x; H = x @ h @ (1 - x)
                        if kind == "lower":
                            f = (F + s * H / (1 + (B + 1) * s)) / W
                            viol = f - phi[m]
                        else:
                            f = (F + s * H / (1 - B * s)) / W
                            viol = phi[m] - f
                        worst = max(worst, viol)
                        assert viol < 1e-10, (rule, kind, s, m, viol)
        print("lemma ok on graph n=%d" % n)
    print("lemma: worst violation (should be <=0 up to fp):", worst)

def exact_cert():
    base = "./"
    rows = [list(map(int, s.split())) for s in open(base + "cert/H.txt")]
    G = witness(); n = 128; S = 10**10
    out = {}
    for rule, Hrows in (("Bd", rows[:n]), ("dB", rows[n:])):
        d = [G.degree(v) for v in range(n)]
        # all quantities scaled by 6 to stay integral: rates 6/d are integral for d in {1,2,3}
        q = [[0] * n for _ in range(n)]
        for v in range(n):
            for u in G[v]:
                q[v][u] = 6 // d[u] if rule == "Bd" else 6 // d[v]
                assert (6 % (d[u] if rule == "Bd" else d[v])) == 0
        w = [6 // d[v] if rule == "Bd" else d[v] for v in range(n)]
        W = sum(w); h = Hrows
        assert all(h[i][i] == 0 for i in range(n))
        assert all(h[i][j] == h[j][i] and h[i][j] >= 0 for i in range(n) for j in range(n))
        t = [sum(r) for r in q]
        emin = None; emax = None
        nbr = [list(G[v]) for v in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j: continue
                if rule == "Bd":
                    a6 = Fr(w[j] * q[j][i])
                else:
                    a6 = Fr(sum(w[k] * q[k][i] * q[k][j] for k in range(n)), 6)
                inc = sum(q[k][i] * h[k][j] for k in nbr[i]) + sum(q[k][j] * h[i][k] for k in nbr[j])
                e = S * a6 + inc - (t[i] + t[j]) * h[i][j]
                emin = e if emin is None or e < emin else emin
                emax = e if emax is None or e > emax else emax
        Bneed = max(Fr(sum(h[v]), S * w[v]) for v in range(n))
        m = Fr(sum(map(sum, h)), S * n * W)
        c = 1 if rule == "Bd" else 2
        b = Fr(n - c, 2 * n)
        B, BK = 65, 64
        sstar = (m - b) / (m * BK + b * (B + 1))     # root of m(1-64s) = b(1+66s)
        # tighter: use actual row bound
        sstar_tight = (m - b) / (m * BK + b * (Bneed + 1))
        print(f"{rule}: e range [{emin},{emax}] (all >0: {emin>0}); row bound needed {float(Bneed):.4f} <= 65: {Bneed<=65}")
        print(f"    m={float(m):.12f}  b={float(b):.12f}  m-b={float(m-b):.6e}")
        print(f"    certified radius s*={float(sstar):.6e} = 1/{float(1/sstar):.0f}; with actual row bound 1/{float(1/sstar_tight):.0f}")
        mar = m * (1 - Fr(BK, 330000)) - b * (1 + Fr(B + 1, 330000))
        print(f"    margin at s=1/330000: {mar} ({float(mar):.4e})")
        out[rule] = (m, b, Bneed)
    return out

if __name__ == "__main__":
    import sys
    if "lemma" in sys.argv: lemma_test()
    if "cert" in sys.argv: exact_cert()

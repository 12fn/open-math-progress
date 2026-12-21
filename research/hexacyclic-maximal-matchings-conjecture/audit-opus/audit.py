#!/usr/bin/env python3
"""Independent referee check of the h=5 counterexample to Chen-Huang-Lei Conj. 3.1.

Built from the paper's definitions only (pp. 624-625); imports nothing from ../check or ../search.
"""
import itertools, sys, json
from collections import Counter
import networkx as nx
import sympy as sp

LEN = {'A': (2, 2), 'B': (1, 3), 'C': (3, 1)}  # alpha, beta, gamma: (d(u_{i-1},u_i), d(v_{i-1},v_i))


def build(word):
    """Hexagon i (1..h) is bounded by rungs u_{i-1}v_{i-1} and u_i v_i (indices mod h),
    a top u_{i-1}-u_i path of length t and a bottom v_{i-1}-v_i path of length b, t+b=4."""
    h = len(word)
    G = nx.Graph()
    hexes = []
    for i in range(h):
        G.add_edge(('u', i), ('v', i))
    for i in range(1, h + 1):
        a, c = (i - 1) % h, i % h
        t, b = LEN[word[i - 1]]
        cyc = []
        top = [('u', a)] + [('t', i, k) for k in range(t - 1)] + [('u', c)]
        bot = [('v', a)] + [('b', i, k) for k in range(b - 1)] + [('v', c)]
        for p in (top, bot):
            for x, y in zip(p, p[1:]):
                G.add_edge(x, y)
        hexes.append(top + bot[::-1])  # cyclic order: top forward, then bottom back
    return G, hexes


def structure_checks(word):
    G, hexes = build(word)
    h = len(word)
    out = {}
    out['V'], out['E'] = G.number_of_nodes(), G.number_of_edges()
    assert out['V'] == 4 * h and out['E'] == 5 * h, out
    hex_edges = []
    for cyc in hexes:
        assert len(cyc) == 6 and len(set(cyc)) == 6
        es = {frozenset((cyc[k], cyc[(k + 1) % 6])) for k in range(6)}
        assert all(G.has_edge(*tuple(e)) for e in es)
        # induced subgraph is exactly a 6-cycle (no chords)
        H = G.subgraph(cyc)
        assert H.number_of_edges() == 6 and all(d == 2 for _, d in H.degree())
        hex_edges.append(es)
    for i in range(h):
        for j in range(i + 1, h):
            shared = hex_edges[i] & hex_edges[j]
            adjacent = (j - i) % h in (1, h - 1)
            assert len(shared) == (1 if adjacent else 0), (word, i, j, shared)
    cnt = Counter(v for cyc in hexes for v in cyc)
    assert max(cnt.values()) <= 2
    assert set().union(*hex_edges) == {frozenset(e) for e in G.edges()}
    # paper's typing uses shortest-path distance in the graph
    for i in range(1, h + 1):
        a, c = (i - 1) % h, i % h
        du = nx.shortest_path_length(G, ('u', a), ('u', c))
        dv = nx.shortest_path_length(G, ('v', a), ('v', c))
        assert (du, dv) == LEN[word[i - 1]], (word, i, du, dv)
    # each hexagon is a face; the hexagon cycles span the cycle space with the two boundary cycles
    out['cycle_rank'] = out['E'] - out['V'] + 1
    out['planar'] = nx.check_planarity(G)[0]
    out['degrees'] = dict(sorted(Counter(d for _, d in G.degree()).items()))
    out['top_cycle_len'] = sum(LEN[x][0] for x in word)
    out['bottom_cycle_len'] = sum(LEN[x][1] for x in word)
    return out


def edge_list(G):
    nodes = sorted(G.nodes(), key=str)
    idx = {v: k for k, v in enumerate(nodes)}
    edges = sorted(tuple(sorted((idx[a], idx[b]))) for a, b in G.edges())
    return len(nodes), edges


def enum_edge_order(n, edges):
    """Method 1: every matching reached once by increasing edge indices; record if maximal."""
    m = len(edges)
    emask = [(1 << a) | (1 << b) for a, b in edges]
    hist = Counter()
    res = []

    def visit(k, U, size, S):
        if all(emask[i] & U for i in range(m)):
            hist[size] += 1
            res.append(S)
        for i in range(k, m):
            if not emask[i] & U:
                visit(i + 1, U | emask[i], size + 1, S | (1 << i))
    visit(0, 0, 0, 0)
    return hist, res


def enum_vertex_branch(n, edges):
    """Method 2: branch on the lowest undecided vertex: match it to an available neighbour, or
    declare it permanently exposed (then none of its neighbours may stay exposed)."""
    adj = [[] for _ in range(n)]
    for k, (a, b) in enumerate(edges):
        adj[a].append((b, k)); adj[b].append((a, k))
    hist = Counter()
    res = []

    def rec(v, matched, exposed, S, size):
        while v < n and (matched >> v) & 1:
            v += 1
        if v == n:
            # exposed vertices form an independent set, everything else matched
            hist[size] += 1; res.append(S); return
        # option a: match v with a later unmatched, non-exposed neighbour
        for w, k in adj[v]:
            if not (matched >> w) & 1 and not (exposed >> w) & 1 and w > v:
                rec(v + 1, matched | (1 << v) | (1 << w), exposed, S | (1 << k), size + 1)
        # option b: v exposed -> no neighbour may be exposed
        if not any((exposed >> w) & 1 for w, _ in adj[v]):
            # mark as decided (use matched bit as 'decided') and exposed
            rec(v + 1, matched | (1 << v), exposed | (1 << v), S, size)
    rec(0, 0, 0, 0, 0)
    return hist, res


def enum_subsets(n, edges, lo, hi):
    """Method 3: brute force over all edge subsets of size lo..hi."""
    m = len(edges)
    emask = [(1 << a) | (1 << b) for a, b in edges]
    hist = Counter()
    for k in range(lo, hi + 1):
        for comb in itertools.combinations(range(m), k):
            U = 0; ok = True
            for i in comb:
                if emask[i] & U: ok = False; break
                U |= emask[i]
            if ok and all(e & U for e in emask):
                hist[k] += 1
    return hist


# ---------- paper's own transfer matrices (p. 627), transcribed by hand ----------
x = sp.symbols('x')
def P(s):
    return sp.sympify(s.replace('x2', 'x**2').replace('x3', 'x**3'), locals={'x': x})
A_rows = """x2 x2 x2 x3+x2 0 0 x3 x3 x3
0 x2 0 2*x2 x2 0 x2 0 0
0 0 x2 2*x2 0 x2 0 x2 0
0 0 0 x2+x 0 0 x2 x2 x2
x 0 x 0 0 0 0 0 0
x x 0 0 0 0 0 0 0
0 0 x x 0 x 0 0 0
0 x 0 x x 0 0 0 0
1 0 0 0 0 0 0 0 0"""
B_rows = """x2 x2 x2 x3+x2 0 0 x3 x3 x3
x 0 x2 x2 0 x2 0 0 0
0 x2 0 2*x2 x2 0 x2 0 0
x 0 x 0 0 0 0 0 0
0 x 0 x2 0 0 0 x2 0
0 0 0 x2+x 0 0 x2 x2 x2
0 x 0 x 0 0 0 0 0
0 0 x x 0 x 0 0 0
0 0 0 x 0 0 0 x 0"""
C_rows = """x2 x2 x2 x3+x2 0 0 x3 x3 x3
0 0 x2 2*x2 0 x2 0 x2 0
x x2 0 x2 x2 0 0 0 0
x x 0 0 0 0 0 0 0
0 0 0 x2+x 0 0 x2 x2 x2
0 0 x x2 0 0 x2 0 0
0 x 0 x x 0 0 0 0
0 0 x x 0 0 0 0 0
0 0 0 x 0 0 x 0 0"""
PM = {k: sp.Matrix([[P(s) for s in r.split()] for r in rows.splitlines()])
      for k, rows in (('A', A_rows), ('B', B_rows), ('C', C_rows))}


def paper_poly(word):
    M = sp.eye(9)
    for c in word:
        M = M * PM[c]
    return sp.Poly(sp.expand(M.trace()), x)


def paper_count_int(word, PI):
    import numpy as np
    M = np.eye(9, dtype=object)
    for c in word:
        M = M.dot(PI[c])
    return int(sum(M[i, i] for i in range(9)))


def canon(w):
    sw = w.translate(str.maketrans('BC', 'CB'))
    cands = []
    for s in (w, sw):
        for r in (s, s[::-1]):
            cands += [r[i:] + r[:i] for i in range(len(r))]
    return min(cands)


def main():
    report = {}
    # 0. validate transcription of the paper's matrices against its own worked examples
    ex = {
        'ABABABABBCBB': [229, 17388, 320268, 1883314, 4018951, 3283883, 1008471, 103372, 2753, 8],
        'AAABBBAAABBB': [104, 10664, 249305, 1748832, 4337889, 4066698, 1500506, 225908, 14591, 388, 4],
        'AABBAABBAABB': [112, 11352, 256356, 1760308, 4259502, 3987102, 1505430, 229206, 13977, 288],
        'ABAABBABAABB': [148, 12992, 268452, 1746492, 4137394, 3800778, 1400631, 201654, 10720, 168, 1],
        'ABABABABABAB': [200, 15528, 290352, 1745402, 3908457, 3501474, 1235045, 148218, 4740, 16],
    }
    tr_ok = {}
    for w, coeffs in ex.items():
        p = paper_poly(w)
        cs = p.all_coeffs()  # highest degree first: x^24 ...
        tr_ok[w] = (p.degree() == 24 and [int(c) for c in cs[:len(coeffs)]] == coeffs
                    and all(c == 0 for c in cs[len(coeffs):]))
    report['paper_examples_match_transcription'] = tr_ok
    print('transcription vs paper examples:', tr_ok, flush=True)

    # 1. structure checks and the two key graphs
    for w in ('BBBBB', 'BBBCC', 'AAAAA'):
        report['struct_' + w] = structure_checks(w)
        print(w, report['struct_' + w], flush=True)

    key = {}
    for w in ('BBBBB', 'BBBCC'):
        G, _ = build(w)
        n, edges = edge_list(G)
        h1, r1 = enum_edge_order(n, edges)
        h2, r2 = enum_vertex_branch(n, edges)
        h3 = enum_subsets(n, edges, 1, 12)
        assert set(r1) == set(r2) and len(r1) == len(set(r1))
        # networkx certification of every enumerated set
        for S in r1:
            M = {edges[i] for i in range(len(edges)) if (S >> i) & 1}
            H = nx.Graph(); H.add_nodes_from(range(n)); H.add_edges_from(edges)
            assert nx.is_maximal_matching(H, M)
        pp = paper_poly(w)
        paper_hist = {int(m[0]): int(c) for m, c in zip(pp.monoms(), pp.coeffs())}
        key[w] = {'edge_order': dict(sorted(h1.items())), 'vertex_branch': dict(sorted(h2.items())),
                  'subsets': dict(sorted(h3.items())), 'paper_trace': dict(sorted(paper_hist.items())),
                  'total': sum(h1.values())}
        print(w, key[w], flush=True)
    report['key'] = key

    # 2. all words of length 5 (and 6) by graph enumeration, vs paper trace
    for h in (5, 6):
        vals = {}
        mism = []
        for t in itertools.product('ABC', repeat=h):
            w = ''.join(t)
            structure_checks(w)
            G, _ = build(w)
            n, edges = edge_list(G)
            hist, _ = enum_edge_order(n, edges)
            z = sum(hist.values())
            vals[w] = z
            pt = paper_poly(w)
            if pt.eval(1) != z or {int(m[0]): int(c) for m, c in zip(pt.monoms(), pt.coeffs())} != dict(hist):
                mism.append(w)
        classes = {}
        for w, z in vals.items():
            classes.setdefault(canon(w), set()).add(z)
        assert all(len(s) == 1 for s in classes.values())
        cz = {c: s.pop() for c, s in classes.items()}
        ranked = sorted(cz.items(), key=lambda kv: kv[1])
        report[f'h{h}'] = {'n_classes': len(cz), 'paper_trace_mismatches': mism,
                           'min': ranked[:4], 'max': ranked[-3:],
                           'argmin': [c for c, z in cz.items() if z == ranked[0][1]],
                           'argmax': [c for c, z in cz.items() if z == ranked[-1][1]]}
        print(h, report[f'h{h}'], flush=True)

    # 3. lengths 7..14 via the (now graph-validated) paper matrices at x=1, necklace reps only
    import numpy as np
    PI = {k: np.array([[int(e.subs(x, 1)) for e in row] for row in M.tolist()], dtype=object)
          for k, M in PM.items()}
    for h in range(5, 13):
        seen = {}
        for t in itertools.product('ABC', repeat=h):
            w = ''.join(t)
            c = canon(w)
            if c in seen:
                continue
            seen[c] = paper_count_int(c, PI)
        ranked = sorted(seen.items(), key=lambda kv: kv[1])
        mn, mx = ranked[0][1], ranked[-1][1]
        report[f'trace_h{h}'] = {'classes': len(seen), 'min': mn,
                                 'argmin': [c for c, z in seen.items() if z == mn],
                                 'second_min': ranked[1] if len(ranked) > 1 else None,
                                 'B^h': seen[canon('B' * h)], 'max': mx,
                                 'argmax': [c for c, z in seen.items() if z == mx]}
        print(h, report[f'trace_h{h}'], flush=True)

    json.dump(report, open('audit_results.json', 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()

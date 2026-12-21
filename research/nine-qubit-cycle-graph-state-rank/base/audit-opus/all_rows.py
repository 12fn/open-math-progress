"""Recompute lower (slice count) and upper (exact product sums) for every row, independently."""
import json
from collections import Counter
from indep_check import load_graphs, amp, flat_rank, stabilizer_words, conflict, check_upper
G = load_graphs()
cuts = json.load(open('../cuts.json')); prods = json.load(open('../products.json'))
stats = Counter(); bad = []
for k, (n, E) in G.items():
    T = amp(n, E); m = n // 2; R = 2 ** m; W = set(stabilizer_words(n, E))
    c = cuts[k]; v = c['v']; avail = {}
    for axis, grp in c['groups'].items():
        for P, S in grp:
            A = [i for i in S if i != v]; B = [i for i in range(n) if i not in S]
            ok = (len(A) == m and P in W and P[v] == axis and all(P[i] == 'I' for i in B)
                  and any(P[i] != 'I' for i in A) and flat_rank(T, n, A) == R and flat_rank(T, n, B) == R)
            if not ok: bad.append((k, P, S))
            avail.setdefault(axis, []).append(P)
    def need(r):
        q = 3 * R // 2 - r
        return sum(2 * (q + any(conflict(a, b) for a in ws for b in ws)) for ws in avail.values())
    lb = next(r for r in range(3 * R // 2 + 1) if need(r) <= r)
    lb = max(lb, R)  # flattening bound
    if lb != c['lower'] and not (c['lower'] < R): bad.append((k, 'lower', lb, c['lower']))
    up = None
    if k in prods:
        if check_upper(n, T, prods[k]): up = len(prods[k])
        else: bad.append((k, 'upper fails'))
    stats[(n, lb, up)] += 1
print('row-level (n, slice-count lower, upper):', sorted(stats.items(), key=str))
print('problems:', bad)

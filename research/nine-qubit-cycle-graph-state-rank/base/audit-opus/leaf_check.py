"""Independent check of the leaf-case finite hypotheses (proof.md §5-6)."""
import json
from itertools import product, combinations
from indep_check import load_graphs, amp, flat_rank, stabilizer_words, conflict, eigen_sign

G = load_graphs()
leaves = json.load(open('../leaves.json'))
for k in ['39', '41', '45']:
    n, E = G[k]
    nb0 = [e for e in E if 0 in e]
    j = [a + b for a, b in nb0][0]
    core = [i for i in range(7) if i not in (0, j)]
    relabel = {v: i for i, v in enumerate(core)}
    Ec = {(relabel[a], relabel[b]) for a, b in E if a in relabel and b in relabel}
    Nj = [relabel[b if a == j else a] for a, b in E if j in (a, b) and (b if a == j else a) in relabel]
    # direct check of (6): H on leaf 0
    T = amp(7, E)
    TA = amp(5, Ec)
    ok6 = True
    for y in product((0, 1), repeat=7):
        val = sum(T[(x0,) + y[1:]] * (-1) ** (x0 * y[0]) for x0 in (0, 1))
        c = tuple(y[i] for i in core)
        if y[0] != y[j]:
            exp = 0
        else:
            exp = 2 * TA[c] * (-1) ** (y[j] * sum(c[i] for i in Nj))
        ok6 &= (val == exp)
    TB = {c: TA[c] * (-1) ** sum(c[i] for i in Nj) for c in TA}
    W = stabilizer_words(5, Ec)
    trip = {}
    good = True
    for Q in combinations(range(5), 3):
        on = [w for w in W if w != 'IIIII' and all(w[i] == 'I' for i in range(5) if i not in Q)]
        if len(on) != 1 or any(on[0][i] == 'I' for i in Q) or flat_rank(TA, 5, list(Q)) != 4:
            good = False
        trip[Q] = on[0]
    words = sorted(trip.values())
    claimed = sorted(leaves[k][1])
    axes_ok = all(len({trip[Q][i] for Q in trip if i in Q and jj in Q}) == 3
                  for i in range(5) for jj in range(5) if i != jj)
    # sign of each word on A and B; affected iff signs differ (complementary eigenspaces)
    signs = {w: (eigen_sign(TA, w), eigen_sign(TB, w)) for w in words}
    affected = [w for w in words if signs[w][0] == -signs[w][1]]
    # also directly: images together span 8 dims on Q <=> rank of [A;B] flattening on Q is 8
    direct = []
    for Q, w in trip.items():
        X = {c + (0,): v for c, v in TA.items()}; X.update({c + (1,): v for c, v in TB.items()})
        if flat_rank(X, 6, list(Q)) == 8: direct.append(w)
    conf = [(a, b) for a, b in combinations(affected, 2) if conflict(a, b)]
    pairrank = all(flat_rank(T0, 5, [a, b]) == 4 for T0 in (TA, TB) for a, b in combinations(range(5), 2))
    print(k, 'leaf nbr', j, 'core', core, 'eq6', ok6, 'every triple single weight-3 word', good,
          'words==leaves.json', words == claimed, 'pairwise 3 axes', axes_ok, 'pair ranks 4', pairrank)
    print('   affected', affected, 'direct==sign', sorted(direct) == sorted(affected), 'conflicting affected pairs', len(conf), conf[:3])

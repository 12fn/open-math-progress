"""Tests of Theorem 15 (the proof is on paper). One store of capacity C, and a line in which all rates except the entry follow one common rhythm.
(1) Schedules with two phases, 200-bit ball arithmetic of python-flint: the current is strictly below the one at the averaged rates in every random case, and equal to it, as far as the balls can tell,
if both rates follow one function. The same function reports a gain for the three-site schedule of Theorem 1, so it can see one.
(2) The path graph of the proof for C = 1, 2, 3: the process reaches the maximum flow (networkx), and the number of entries is a matroid rank function (all sets of up to six entry rings)."""
import sys
if not __debug__: raise SystemExit('do not run with -O: it switches the checks off')
if __name__ == '__main__' and len(sys.argv) > 1: raise SystemExit('unknown argument')
import itertools, random
import networkx as nx
from flint import arb, arb_mat, fmpq, ctx
ctx.prec = 200
q = lambda a, b=1: fmpq(a, b)

def store(C):
    """moves of a store: bond 0 raises the number, bond 1 lowers it"""
    return C + 1, [[(n, n + 1) for n in range(C)], [(n, n - 1) for n in range(1, C + 1)]]

def line(L):
    """moves of the exclusion process with L sites; site i is bit i-1"""
    M = []
    for k in range(L + 1):
        M.append([])
        for s in range(1 << L):
            if (k == 0 or s >> (k - 1) & 1) and (k == L or not s >> k & 1):
                M[k].append((s, s - (1 << (k - 1) if k else 0) + (1 << k if k < L else 0)))
    return 1 << L, M

def solve(rows, n):
    x = arb_mat(rows[:-1] + [[arb(1)] * n]).solve(arb_mat([[0]] * (n - 1) + [[1]]))
    return [x[i, 0] for i in range(n)]

def steady(model, r):
    n, moves = model; A = [[arb(0)] * n for _ in range(n)]
    for k, m in enumerate(moves):
        for i, j in m: A[j][i] += arb(r[k]); A[i][i] -= arb(r[k])
    p = solve(A, n); return arb(r[0]) * sum((p[i] for i, _ in moves[0]), arb(0))

def periodic(model, phases):
    """entries per unit of time; the state n of the big matrix counts the entries"""
    n, moves = model; X = arb_mat([[int(i == j) for j in range(n + 1)] for i in range(n + 1)]); T = sum((t for t, _ in phases), q(0))
    for t, r in phases:
        A = [[arb(0)] * (n + 1) for _ in range(n + 1)]
        for k, m in enumerate(moves):
            for i, j in m:
                A[j][i] += arb(r[k] * t); A[i][i] -= arb(r[k] * t)
                if k == 0: A[n][i] += arb(r[k] * t)
        X = arb_mat(A).exp() * X
    p = solve([[X[i, j] - int(i == j) for j in range(n)] for i in range(n)], n)
    return sum((X[n, j] * p[j] for j in range(n)), arb(0)) / arb(T)

def compare(model, phases):
    """-1: certified loss, 1: certified gain, 0: the balls overlap"""
    T = sum((t for t, _ in phases), q(0)); mean = [sum((t * r[k] for t, r in phases), q(0)) / T for k in range(len(phases[0][1]))]
    d = periodic(model, phases) - steady(model, mean); assert d.rad() < arb(10) ** -20, 'the balls are too wide'
    return -1 if d < 0 else 1 if d > 0 else 0

rng = random.Random(5); u = lambda: q(rng.choice([1, 2, 3, 5, 8, 13, 40, 100]), rng.choice([1, 3, 10, 30]))
def balls():
    loss = 0
    for C in (1, 2, 3, 5):
        for i in range(60):
            t, s, a, b, d, e = (u() for _ in range(6))
            if i % 3 == 0: e = d            # only the entry varies
            if a == b: b = a / 2
            if a * e == b * d: e = 2 * e    # not one common rhythm
            assert compare(store(C), [(t, [a, d]), (s, [b, e])]) == -1, 'a store without a loss: capacity %d' % C
            loss += 1
        t, s, a, d = (u() for _ in range(4))
        assert compare(store(C), [(t, [a, d]), (s, [3 * a, 3 * d])]) == 0, 'one common rhythm must change nothing'
    print('one store of capacity 1, 2, 3 or 5, entry and exit vary, two phases: a certified loss in all %d cases' % loss)
    n = 0
    for i in range(40):
        L = 2 + i % 3; t, s, a, b, f = (u() for _ in range(5)); r = [u() for _ in range(L)]
        if a == b: b = a / 2
        if b == a * f: f = 2 * f
        assert compare(line(L), [(t, [a] + r), (s, [b] + [f * x for x in r])]) == -1, 'a line with one common rhythm behind the entry without a loss'
        n += 1
    print('2 to 4 sites, one common rhythm behind the entry: a certified loss in all %d cases' % n)
    F = [(q(1, 5), [q(19, 20), q(15), q(1, 20), q(1)]), (q(1, 5), [q(1, 20), q(15), q(19, 20), q(1)])]
    assert compare(line(3), F) == 1, 'the known gain of Theorem 1 is not seen'
    print('three sites, schedule of Theorem 1: a certified gain is reported')

def entries(C, word, X):
    n = N = 0
    for i, w in enumerate(word):
        if w == 'a' and i in X and n < C: n += 1; N += 1
        if w == 'd' and n > 0: n -= 1
    return N

def flow(C, word, X):
    G = nx.DiGraph(); G.add_node('source'); G.add_node('sink')
    for i, w in enumerate(word):
        G.add_edge(i, i + 1, capacity=C)
        if w == 'a' and i in X: G.add_edge('source', ('in', i), capacity=1); G.add_edge(('in', i), i, capacity=1)
        if w == 'd': G.add_edge(i, ('out', i), capacity=1); G.add_edge(('out', i), 'sink', capacity=1)
    G.add_edge(len(word), 'sink', capacity=C)
    return nx.maximum_flow_value(G, 'source', 'sink')

def graph():
    flows = full = 0
    for C in (1, 2, 3):
        for _ in range(40):
            na = rng.randint(2, 6); word = ['a'] * na + ['d'] * rng.randint(0, 6); rng.shuffle(word); pos = [i for i, w in enumerate(word) if w == 'a']
            F = {}
            for k in range(na + 1):
                for X in itertools.combinations(pos, k): F[frozenset(X)] = entries(C, word, X)
            for X in rng.sample(list(F), 4) + [frozenset(pos)]:
                assert flow(C, word, X) == F[X], 'the process does not reach the maximum flow'
                flows += 1; full += F[X] < len(X)
            for X in F:
                assert F[X] <= len(X)
                for x in pos:
                    if x in X: continue
                    assert 0 <= F[X | {x}] - F[X] <= 1, 'not a matroid rank'
                    for y in pos:
                        if y > x and y not in X: assert F[X | {x}] + F[X | {y}] >= F[X | {x, y}] + F[X], 'not a matroid rank'
    assert flows == 600 and full > 100, 'too few cases'
    print('path graph: %d maximum flows agree with the process, %d of them with a refused entry; matroid rank in 120 ring orders' % (flows, full))

if __name__ == '__main__':
    balls(); graph(); print('CHECK PASSED')

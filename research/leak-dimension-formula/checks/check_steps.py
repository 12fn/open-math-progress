"""Two ingredients of the proof of Theorem 4, modulo p = 2^61 - 1 at random points (evidence, not certificates).

1. Step 1 and Lemma 4, for a strongly connected sink C with one output o.  Let y be the column o of A_C (r entries).
   det(s - A_C) is affine in y; its r coefficient functions are independent at any r points; if r < |C|, no y makes it vanish
   at r + 1 given points.  All strongly connected graphs with 2 to 4 vertices, and random ones with 5 to 7.
2. Step 3: if all flows into C end at one vertex of C, the span R'_{C,U} of the upstream covectors is the same for a generic A_C
   and for one with a given eigenvalue.  Control: with two or three entry vertices it changes for some sinks.
"""
import leaks as X
from leaks import rnd, p

rnd.seed(1)


def det(M):
    M = [r[:] for r in M]
    out = 1
    for c in range(len(M)):
        q = next((r for r in range(c, len(M)) if M[r][c] % p), None)
        if q is None:
            return 0
        if q != c:
            M[c], M[q] = M[q], M[c]
            out = -out
        out = out * M[c][c] % p
        f = pow(M[c][c], -1, p)
        for r in range(c + 1, len(M)):
            g = M[r][c] * f % p
            if g:
                M[r] = [(x - g * z) % p for x, z in zip(M[r], M[c])]
    return out % p


def value(A, C, mu):
    """det(mu - A_C)"""
    return det([[((mu if i == j else 0) - A[i][j]) % p for j in C] for i in C])


def strong(n, E):
    return len(X.reach(E, [0])) == n == len(X.reach(E, [0], back=True))


def sink_test(n, E):
    rows = [0] + [i for j, i in E if j == 0]                    # places of column o = 0
    r = len(rows)
    A = X.generic(n, E)
    mus = [rnd.randrange(p) for _ in range(r + 1)]

    def at(y):
        B = [q[:] for q in A]
        for i, x in zip(rows, y):
            B[i][0] = x % p
        return [value(B, range(n), mu) for mu in mus]
    zero = at([0] * r)
    lin = [[(x - z) % p for x, z in zip(at([int(i == j) for i in range(r)]), zero)] for j in range(r)]     # m_j at the points
    y = [rnd.randrange(p) for _ in range(r)]
    assert at(y) == [(z + sum(c * m[t] for c, m in zip(y, lin))) % p for t, z in enumerate(zero)], 'not affine'
    assert X.rank([m[:r] for m in lin]) == r, 'Lemma 4(a)'
    if r < n:
        assert X.rank(lin + [zero]) == r + 1, 'Lemma 4(b)'


count = 0
for n in (2, 3, 4):
    P = [(j, i) for j in range(n) for i in range(n) if i != j]
    for m in range(1 << len(P)):
        E = [e for k, e in enumerate(P) if m >> k & 1]
        if strong(n, E):
            sink_test(n, E)
            count += 1
assert count == 1625
more = 0
while more < 3000:
    n = rnd.randint(5, 7)
    P = [(j, i) for j in range(n) for i in range(n) if i != j]
    E = rnd.sample(P, rnd.randint(n, len(P)))
    if strong(n, E):
        sink_test(n, E)
        more += 1
print('Lemma 4 and the degree bound:', count, 'sinks (all with 2 to 4 vertices) and', more, 'random ones, no failure')


def upstream(n, E, In, Out, A, u):
    """R'_{C,U}: covectors of the outputs in C that use only entries with head in U = {0..u-1}, in reduced form."""
    order = [k for k, (j, i) in enumerate(E) if i >= u] + [len(E) + v for v in range(u, n)]
    rest = [k for k in range(len(E) + n) if k not in order]
    e = X.Echelon([[r[k] for k in order + rest] for r in X.differentials(n, E, In, Out, A)])
    return [r for c, r in e.rows if not any(r[:len(order)])]


done = {1: 0, 2: 0}
changed = {1: 0, 2: 0}
while min(done.values()) < 700:
    u, m = 4, rnd.randint(3, 4)
    n = u + m
    C = range(u, n)
    entry = rnd.sample(C, rnd.choice([1, 2, 3]))
    E = [(j, i) for j in range(u) for i in range(u) if i != j and rnd.random() < .4]
    E += [(j, i) for j in range(u) for i in entry if rnd.random() < .6]
    E += [(j, i) for j in C for i in C if i != j and rnd.random() < .45]
    Out = sorted(rnd.sample(C, rnd.choice([1, 1, 2])))
    if X.reach(E, [u]) != set(C) or len(X.reach(E, [Out[0]], back=True)) < n:
        continue
    In = rnd.sample(range(u), rnd.randint(1, 2)) + [v for v in C if rnd.random() < .15]
    kind = min(2, len({i for j, i in E if j < u and i in C}))
    if done[kind] >= 700:
        continue
    A = X.generic(n, E)
    B = [r[:] for r in A]
    for j, i in E:
        if j >= u:
            B[i][j] = rnd.randrange(1, p)
    for v in C:
        B[v][v] = rnd.randrange(p)
    mu = rnd.randrange(p)
    v = rnd.choice(C)
    B[v][v] = 0
    f0 = value(B, C, mu)
    B[v][v] = 1
    f1 = value(B, C, mu)
    B[v][v] = f0 * pow(f0 - f1, -1, p) % p                       # now det(mu - B_C) = 0
    assert value(B, C, mu) == 0
    a, b = upstream(n, E, In, Out, A, u), upstream(n, E, In, Out, B, u)
    same = X.rank(a) == X.rank(b) == X.rank(a + b)
    done[kind] += 1
    changed[kind] += not same
print('Step 3, one entry vertex:', done[1], 'sinks, span changed in', changed[1])
print('Step 3, control with two or three entry vertices:', done[2], 'sinks, span changed in', changed[2])
assert changed[1] == 0
assert changed[2] > 0
print('OK: ingredients of Theorem 4')

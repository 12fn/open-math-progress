"""Checks for PROOF.md: intractable sets of perfect matchings and of alternating circuits in the graphs G(k, M).
Everything is exact: exhaustive search, integers and linear algebra modulo 2. Standard Python, no packages.
Run: python3 check.py"""
import random
from itertools import combinations


# ---------- general tools ----------
def edge(a, b):
    return (a, b) if a < b else (b, a)


def perfect_matchings(vertices, edges):
    """all perfect matchings, by exhaustive search"""
    nb = {x: set() for x in vertices}
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    out = []

    def go(free, chosen):
        if not free:
            out.append(frozenset(chosen))
            return
        x = free[0]
        for y in free[1:]:
            if y in nb[x]:
                go([z for z in free if z != x and z != y], chosen + [edge(x, y)])
    go(sorted(vertices), [])
    assert len(set(out)) == len(out)
    return out


def minus(matching, tail):
    """1 for a minus sign, 0 for a plus sign, compared with the sorted list of the vertices.
    The edges are written one after the other, each from tail to head; count the inversions of this row."""
    row = []
    for e in sorted(matching):
        row += [tail[e], e[0] + e[1] - tail[e]]
    return sum(row[i] > row[j] for i in range(len(row)) for j in range(i + 1, len(row))) % 2


def relations(P, edges):
    """a basis of all sets of members of P that cover every edge an even number of times, as bit masks"""
    lead, out = {}, []
    for a, p in enumerate(P):
        m, c = sum(1 << b for b, e in enumerate(edges) if e in p), 1 << a
        while m:
            h = m.bit_length()
            if h not in lead:
                lead[h] = (m, c)
                break
            m ^= lead[h][0]
            c ^= lead[h][1]
        if not m:
            out.append(c)
    return out


def all_sums(basis):
    c = 0
    for g in range(1, 1 << len(basis)):
        c ^= basis[(g & -g).bit_length() - 1]
        yield c


def one_circuit(x):
    nb = {}
    for a, b in x:
        nb.setdefault(a, []).append(b)
        nb.setdefault(b, []).append(a)
    if not x or any(len(v) != 2 for v in nb.values()):
        return False
    start = p = next(iter(nb))
    q, steps = nb[p][0], 1
    while q != start:
        p, q = q, nb[q][0] if nb[q][0] != p else nb[q][1]
        steps += 1
    return steps == len(x)


# ---------- the graphs G(k, M) of Norine and Thomas ----------
class Graph:
    """vertices as numbers: u_i = i, v_i = n + i, w1 = 2n, w2 = 2n + 1; i in M stands for the edge {i, i+1} of the cycle"""
    def __init__(self, n, M=()):
        self.n, self.M = n, tuple(M)
        self.w1, self.w2 = 2 * n, 2 * n + 1
        E = set()
        for i in range(n):
            j = (i + 1) % n
            E.add(edge(i, n + i))
            E |= {edge(i, n + j), edge(n + i, j)} if i in M else {edge(i, j), edge(n + j, self.w1), edge(n + i, self.w2)}
        self.V, self.E = list(range(2 * n + 2)), sorted(E)
        self.P = perfect_matchings(self.V, self.E)
        # segments in cyclic order, starting at the beginning of one
        s = next(i for i in range(n) if (i - 1) % n not in M)
        self.seg, i = [], 0
        while i < n:
            a = (s + i) % n
            self.seg.append((a, (a + 1) % n) if a in M else (a,))
            i += len(self.seg[-1])
        self.N = len(self.seg)

    def orientation(self, seed=None):
        """the tail of every edge. No seed: w -> v, u -> v, u_i -> u_(i+1), as on the page; otherwise random"""
        if seed is not None:
            r = random.Random(seed)
            return {e: r.choice(e) for e in self.E}
        n = self.n
        return {e: e[1] if e[1] >= 2 * n or e == (0, n - 1) else e[0] for e in self.E}


def matchings_of_cycle(n):
    """up to rotation and reflection"""
    S = set()
    for r in range(n // 2 + 1):
        for c in combinations(range(n), r):
            if not any((i + 1) % n in c for i in c):
                S.add(min(tuple(sorted((s * i + t) % n for i in c)) for t in range(n) for s in (1, -1)))
    return sorted(S, key=lambda c: (len(c), c))


def smallest_intractable(G, seed=None):
    """goes through ALL sets with property (a); returns their number, the smallest size with (b), and how many have it"""
    t = G.orientation(seed)
    neg = sum(minus(p, t) << a for a, p in enumerate(G.P))
    sizes = [bin(c).count('1') for c in all_sums(relations(G.P, G.E)) if bin(c & neg).count('1') % 2]
    return (min(sizes), sizes.count(min(sizes))) if sizes else (None, 0)


def smallest_circuit_set(G):
    """breadth-first search over all sums of alternating circuits; one more bit counts the clockwise even ones"""
    t, top = G.orientation(), 1 << len(G.E)
    code = {p: sum(1 << b for b, e in enumerate(G.E) if e in p) | top * minus(p, t) for p in G.P}
    C = {code[p] ^ code[q] for p, q in combinations(G.P, 2) if one_circuit(p ^ q)}
    seen, layer, size = {0}, {0}, 0
    while layer and top not in layer:
        layer = {x ^ c for x in layer for c in C} - seen
        seen |= layer
        size += 1
    return size if layer else None


# the six 1-factors that Fischer and Little (2001) print for K_{3,3} and for their graphs Gamma_1 and Gamma_2
SIX = {'K33': 'ab cd ef, ab cf de, ad cf be, ad bc ef, af bc de, af cd be',
       'Gamma1': 'ab cd ef gh ij kl, bc de fg hi jk al, ad ej bc fg hi kl, bg hk cd ef ij al, ci fl ab de gh jk, ad bg ci ej hk fl',
       'Gamma2': 'ab cd ef gh ij kl, bc de fg hi jk al, el ab cd fg hi jk, dh gk bc ef ij al, ai bf cj de gh kl, ai bf cj dh el gk'}


def test_six(text):
    F = [frozenset(edge(*(ord(x) - 97 for x in e)) for e in f.split()) for f in text.split(', ')]
    E = sorted(set().union(*F))
    assert len(set(F)) == 6 and all(sorted(x for e in f for x in e) == list(range(2 * len(f))) for f in F)
    assert all(sum(e in f for f in F) == 2 for e in E)                             # property (a)
    assert sum(minus(f, {e: e[0] for e in E}) for f in F) % 2 == 1                 # property (b)
    C = [c for c in combinations(range(6), 2) if one_circuit(F[c[0]] ^ F[c[1]])]
    assert any(len(set(sum(t, ()))) == 6 for t in combinations(C, 3))              # three pairs, three circuits
    return max(x for e in E for x in e) + 1, len(E)


# ---------- the steps of PROOF.md, Sections 3 to 7 ----------
def member(G, j, s, crossed):
    """the perfect matching of type (j, s) in which the untouched pairs in `crossed` are crossed and the others straight"""
    n, N = G.n, G.N
    p = {edge(G.seg[j][-1], G.seg[(j + 1) % N][0])}
    for r, q in enumerate(G.seg):
        if r not in (j, (j + 1) % N):
            if r in crossed and len(q) == 2:
                p |= {edge(q[0], n + q[1]), edge(q[1], n + q[0])}
            else:
                p |= {edge(i, n + i) for i in q}
        else:
            w = G.w1 if (r == j) == (s == '+') else G.w2
            v = q[0] if w == G.w1 else q[-1]
            p.add(edge(n + v, w))
            if len(q) == 2:
                p.add(edge(q[0] if r == j else q[1], n + q[0] + q[1] - v))
    return frozenset(p)


def steps(G, seeds=(None, 1, 2)):
    n, N, P = G.n, G.N, set(G.P)
    where = {i: r for r, q in enumerate(G.seg) for i in q}
    f = [edge(G.seg[j][-1], G.seg[(j + 1) % N][0]) for j in range(N)]
    assert len(set(f)) == N and sorted(f) == [e for e in G.E if e[1] < n]

    def kind(p):
        J = [j for j in range(N) if f[j] in p]
        assert len(J) == 1
        to = {w: where[e[0] - n] for e in p for w in e if w >= 2 * n}
        assert sorted(to.values()) == sorted({J[0], (J[0] + 1) % N})
        return J[0], '+' if to[G.w1] == J[0] else '-'
    T = {p: kind(p) for p in P}
    K = [(j, s) for j in range(N) for s in '+-']
    # Section 4, with the directions given there: the sign depends only on the type; (j,+) and (j,-) are opposite iff S_(j+1) is a single
    t = {e: e[0] if e[1] == G.w2 or e[1] < n or (e[0] in G.M and e[1] != n + e[0]) else e[1] for e in G.E}
    Z = {x: {minus(p, t) for p in P if T[p] == x} for x in K}
    assert all(len(z) == 1 for z in Z.values())
    assert all((Z[j, '+'] != Z[j, '-']) == (len(G.seg[(j + 1) % N]) == 1) for j in range(N))
    # every relation of a basis: the 2N numbers n(j,+-) and the number of minus signs have the same parity
    B = relations(G.P, G.E)
    for seed in seeds:
        t = G.orientation(seed)
        S = {p: minus(p, t) for p in P}
        for c in B:
            A = [p for a, p in enumerate(G.P) if c >> a & 1]
            assert {sum(T[p] == x for p in A) % 2 for x in K} == {sum(S[p] for p in A) % 2}
    plus = [member(G, j, '+', ()) for j in range(N)]
    neg = [member(G, j, '-', ((j - 1) % N,)) for j in range(N)]
    A = plus + neg
    assert set(A) <= P and [T[p] for p in A] == [(j, '+') for j in range(N)] + [(j, '-') for j in range(N)]
    assert len(set(A)) == 2 * N and all(sum(e in p for p in A) % 2 == 0 for e in G.E)
    assert sum(S[p] for p in A) % 2 == 1
    assert all(one_circuit(plus[j] ^ neg[(j + 1) % N]) for j in range(N))
    return len(B)


if __name__ == '__main__':
    print('1. M empty, n odd: 2n perfect matchings; exactly one non-empty set covers every edge an even number of times;')
    print('   it has all 2n members and an odd number of minus signs (orientation of the page and 4 random ones)')
    for n in (3, 5, 7, 9, 11, 13):
        G = Graph(n)
        full = (1 << 2 * n) - 1
        assert len(G.V) == 2 * n + 2 and len(G.E) == 4 * n and len(G.P) == 2 * n
        assert relations(G.P, G.E) == [full]
        L = [sum(minus(p, G.orientation(s)) for p in G.P) for s in (None, 1, 2, 3, 4)]
        assert all(x % 2 for x in L)
        print(f'   n = {n}: {len(G.V)} vertices, {len(G.E)} edges, {len(G.P)} perfect matchings, minus signs {L}')
    print('2. smallest intractable set, going through ALL sets with property (a)')
    for k in (2, 3, 4):
        for M in matchings_of_cycle(2 * k + 1):
            if k < 4 or len(M) < 2:
                G = Graph(2 * k + 1, M)
                r = smallest_intractable(G)
                assert r[0] == 2 * G.N == smallest_intractable(G, 7)[0]
                print(f'   k = {k}, |M| = {len(M)}: {len(G.V)} vertices, {len(G.E)} edges, {len(G.P)} perfect matchings, '
                      f'smallest size {r[0]}, sets of this size {r[1]}')
                if k < 4:
                    assert smallest_circuit_set(G) == G.N
    print('   k = 2, 3: the smallest intractable set of alternating circuits has N = 2k + 1 - |M| members')
    print('3. every step of the proof for all M up to symmetry, k = 2, ..., 5: types, signs, parity, the set A, the N circuits')
    for k in range(2, 6):
        L = matchings_of_cycle(2 * k + 1)
        top = 0
        for M in L:
            G = Graph(2 * k + 1, M)
            steps(G)
            top = max(top, len(G.P))
        print(f'   k = {k}: {len(L)} graphs, up to {top} perfect matchings, all steps correct')
    print('4. the sets of six printed by Fischer and Little: intractable, and three pairs give three single circuits')
    print('   ' + ', '.join('%s: %d vertices, %d edges' % (name, *test_six(text)) for name, text in SIX.items()))
    print('5. false statements must be recognised as false')
    bad = 0
    assert smallest_intractable(Graph(5))[0] != 6                                  # Conjecture 1
    bad += 1
    assert smallest_intractable(Graph(5, (0,)))[0] != 6
    bad += 1
    for n in (4, 6):                                                               # even n: no intractable set
        assert smallest_intractable(Graph(n)) == (None, 0)
        bad += 1
    G = Graph(5, (0,))
    A = [member(G, j, s, ()) for j in range(4) for s in '+-']                      # nothing crossed: (a) fails
    assert not all(sum(e in p for p in A) % 2 == 0 for e in G.E)
    bad += 1
    r = next(r for r in range(4) if len(G.seg[r]) == 2)                            # types (j,+), (j,-) that differ
    j = (r + 1) % 4                                                                # also in an untouched pair: two circuits
    assert one_circuit(member(G, j, '+', ()) ^ member(G, j, '-', ()))
    assert not one_circuit(member(G, j, '+', ()) ^ member(G, j, '-', (r,)))
    bad += 1
    print(f'   {bad} planted errors are caught')
    print('ALL TESTS PASS')

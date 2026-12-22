"""Exact experiments for PROOF.md. Run python3 -I verify.py (standard library)."""
from collections import Counter
from random import Random

# (a,b) denotes a+b*w, w^2=w-1. All numbers are pairs of Python integers.
O, I, W, WBAR = (0, 0), (1, 0), (0, 1), (1, -1)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def neg(x):
    return -x[0], -x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*(c+d)


def norm(x):
    a, b = x
    return a*a+a*b+b*b


def divexact(x, y):
    a, b = y
    c, d = mul(x, (a+b, -b))
    s = norm(y)
    assert s and c % s == d % s == 0
    return c//s, d//s


UNITS = [I, W, neg(WBAR), neg(I), neg(W), WBAR]


def uniform_norm(B):
    c = norm(B[0][0])
    assert all(len(row) == len(B) and all(norm(x) == c for x in row) for row in B)
    return c


# Construction. All indices here start at zero.
def alternating(k):
    return [I if i % 2 == 0 else neg(I) for i in range(k)]


def correct(H, v, t, b, prefix):
    q = len(v)
    for i in range(q-2):
        c = mul(b, sub(t, v[i]))
        rows = range(i+2) if prefix or i % 2 == 0 else range(i+2, q)
        for j in rows:
            H[j][i] = add(H[j][i], c)
            H[j][i+1] = sub(H[j][i+1], c)


def seed(q, epsilon, b=I):
    v = alternating(q-2)
    tail = {1: (W, WBAR), 0: (W, neg(W)), -1: (neg(W), neg(WBAR))}
    v.extend(tail[epsilon - q % 2])
    H = [[mul(b, x) for x in v] for _ in range(q)]
    correct(H, v, v[-2], b, True)
    return H


def split(B, groups):
    copies = [(j, phase) for j, v in enumerate(groups) for phase in v]
    return [[mul(B[i][j], phase) for j, phase in copies] for i, _ in copies]


def append_block(B, m):
    n = len(B)
    assert n and m >= 1
    if m == 1:
        return split(B, [[W, WBAR]] + [[I]]*(n-1))
    if B[0][0] == O:
        H = seed(m, 0)
        for _ in range(n):
            H = append_block(H, 1)
        return H
    if n == 1 and m % 2:
        return seed(m+1, 1, B[0][0])
    q = m + 1 - m % 2
    v = alternating(q)
    groups = [v] + [[I]]*(n-1)
    if m % 2:
        groups[1] = [W, WBAR]
    H = split(B, groups)
    correct(H, v, W, B[0][0], False)
    if m % 2:
        for row in H[1:q]:
            row[q], row[q+1] = row[q+1], row[q]
    return H


# Jordan analysis. No access to the groups, basis, correction, or requested m.
def product(A, B):
    cols = list(zip(*B))
    out = []
    for row in A:
        result = []
        for col in cols:
            a = b = 0
            for (u, v), (x, y) in zip(row, col):
                a += u*x-v*y
                b += u*y+v*(x+y)
            result.append((a, b))
        out.append(result)
    return out


def rank(A):
    # Bareiss elimination with row pivoting, skipping zero columns.
    X = [row[:] for row in A]
    r, prev = 0, I
    n = len(X)
    for j in range(n):
        pivot = next((i for i in range(r, n) if X[i][j] != O), None)
        if pivot is None:
            continue
        X[r], X[pivot] = X[pivot], X[r]
        p = X[r][j]
        for i in range(r+1, n):
            x = X[i][j]
            for k in range(j+1, n):
                u = sub(mul(p, X[i][k]), mul(x, X[r][k]))
                X[i][k] = divexact(u, prev)
            X[i][j] = O
        r, prev = r+1, p
    return r


def characteristic(A):
    # Newton identities, descending coefficients starting with the leading 1.
    p, tr, P = [I], [], A
    n = len(A)
    for k in range(1, n+1):
        if k > 1:
            P = product(P, A)
        trace = O
        for j in range(n):
            trace = add(trace, P[j][j])
        tr.append(trace)
        s = O
        for a, b in zip(p, reversed(tr)):
            s = sub(s, mul(a, b))
        p.append(divexact(s, (k, 0)))
    return p


def blocks(A, lam, mult):
    if mult == 0:
        return ()
    n = len(A)
    X = [row[:] for row in A]
    for i in range(n):
        X[i][i] = sub(X[i][i], lam)
    # Nullity increases by the number of blocks with length >= k.
    P, old, counts = X, 0, []
    for _ in range(mult):
        nullity = n-rank(P)
        assert old < nullity <= mult
        counts.append(nullity-old)
        if nullity == mult:
            break
        old, P = nullity, product(P, X)
    counts.append(0)
    assert all(a >= b for a, b in zip(counts, counts[1:]))
    return tuple(k for k in range(1, len(counts)) for _ in range(counts[k-1]-counts[k]))


# Reduction modulo a prime and a root of X^2-X+1. A coprime reduction
# certifies that the monic polynomial has no repeated complex root.
PRIMES = (1009, 997, 991)
ROOTS = [(p, x) for p in PRIMES for x in range(p) if (x*x-x+1) % p == 0]


def squarefree_certificate(f):
    if len(f) <= 2:
        return True
    return any(coprime_mod(f, p, root) for p, root in ROOTS)


def coprime_mod(f, P0, R0):
    a = [(u+R0*v) % P0 for u, v in reversed(f)]
    b = [(i*a[i]) % P0 for i in range(1, len(a))]
    while b:
        inv = pow(b[-1], -1, P0)
        while len(a) >= len(b):
            c = a[-1]*inv % P0
            for i, x in enumerate(reversed(b)):
                a[-1-i] = (a[-1-i]-c*x) % P0
            while a and a[-1] == 0:
                a.pop()
        a, b = b, a
    return len(a) == 1


def jordan(A):
    p = characteristic(A)
    mult = 0
    while p[-1] == O:
        p.pop()
        mult += 1
    zero = blocks(A, O, mult)
    others = []
    if not squarefree_certificate(p):
        # Recover repeated nonzero Eisenstein eigenvalues in the test range.
        # If this cannot certify all remaining roots, fail the run.
        for a in range(-12, 13):
            for b in range(-12, 13):
                lam, copies = (a, b), 0
                while len(p) > 1:
                    q = [I]
                    for coeff in p[1:]:
                        q.append(add(coeff, mul(lam, q[-1])))
                    if q[-1] != O:
                        break
                    p, copies = q[:-1], copies+1
                if copies:
                    others.append((lam, blocks(A, lam, copies)))
        assert squarefree_certificate(p), ('unresolved roots', p)
    # Each root of the residual polynomial is a single size-one block.
    assert sum(zero)+sum(sum(bl) for _, bl in others)+len(p)-1 == len(A)
    return zero, tuple(others), tuple(p)


def shear(B, rng):
    # A = (I+c E_ij) B (I-c E_ij), with known similarity back to B.
    A = [row[:] for row in B]
    for _ in range(len(A) if len(A) > 1 else 0):
        i, j = rng.sample(range(len(A)), 2)
        c = rng.choice(UNITS)
        A[i] = [add(x, mul(c, y)) for x, y in zip(A[i], A[j])]
        for row in A:
            row[j] = sub(row[j], mul(row[i], c))
    return A


def main():
    assert __debug__, 'run without -O'
    rng = Random(330714)
    stats = Counter()
    coverage = Counter()

    def check(B, sizes, tag, target=None):
        c = uniform_norm(B)
        A = shear(B, rng)
        z, other, simple = jordan(A)
        if target is not None:
            assert z == tuple(sorted(target)), (z, target)
        alphabet = {mul(x, u) for row in B for x in row for u in UNITS} if c else set(UNITS+[O])
        H = B
        for m in sizes:
            H = append_block(H, m)
            uniform_norm(H)
            assert all(x in alphabet for row in H for x in row)
        assert uniform_norm(H) == (c or int(max(sizes) > 1))
        actual = jordan(H)
        expected = (tuple(sorted(z+tuple(sizes))), other, simple)
        assert actual == expected, (tag, B, sizes, expected, actual)
        stats[tag] += 1
        coverage['singular' if z else 'invertible'] += 1
        coverage['old zero chain of length >= 2'] += int(any(k > 1 for k in z))
        coverage['repeated nonzero eigenvalue'] += int(bool(other))
        coverage['defective nonzero eigenvalue'] += int(any(max(bl) > 1 for _, bl in other))
        coverage['multiple appended blocks'] += int(len(sizes) > 1)
        coverage['maximum output order'] = max(coverage['maximum output order'], len(H))
        return actual

    # Two orbits of Eisenstein integers of norm 7, giving more than six phases.
    phases = [mul(a, u) for a in [(2, 1), (3, -1)] for u in UNITS]
    assert len(set(phases)) == 12 and all(norm(x) == 7 for x in phases)
    for n in range(1, 8):
        for m in range(1, 10):
            for trial in range(12):
                alphabet = UNITS if trial % 2 else phases
                B = [[rng.choice(alphabet) for _ in range(n)] for _ in range(n)]
                if n > 1 and trial % 3 == 0:
                    B[-1] = B[0][:]
                check(B, (m,), 'random n='+str(n))
    for n in range(1, 5):
        for m in range(1, 11):
            check([[O]*n for _ in range(n)], (m,), 'zero', (1,)*n)
    for n in range(2, 9):
        for m in range(1, 8):
            check(seed(n, 0), (m,), 'already nilpotent', (n,))
    # Example 5.12 in Baker et al. with lambda = 1, w^2 = -conjugate(w).
    F = [[I, neg(I), neg(WBAR)], [neg(WBAR), WBAR, neg(I)], [I, neg(I), W]]
    assert jordan(F) == ((1,), ((I, (2,)),), (I,))
    G = [[I if i == j else neg(I) for j in range(4)] for i in range(4)]
    assert jordan(G)[1] == (((-2, 0), (1,)), ((2, 0), (1, 1, 1)))
    for m in range(1, 11):
        check(F, (m,), 'defective nonzero', (1,))
        check(G, (m,), 'semisimple repeated', ())
    for m in range(1, 13):
        H = seed(m+1, 1)
        assert uniform_norm(H) == 1 and jordan(H) == ((m,), (), (I, neg(I)))
    for k in range(100):
        n = rng.randrange(1, 6)
        B = [[rng.choice(phases) for _ in range(n)] for _ in range(n)]
        sizes = tuple(rng.randint(1, 4) for _ in range(rng.randint(2, 4)))
        check(B, sizes, 'random multiblock')
    for sizes in [(1, 1, 1), (1, 2, 2), (3, 3, 4), (2, 1, 5, 1)]:
        check([[O]], sizes, 'zero multiblock', (1,))
    # Exhaust all partitions up to weight nine with a mixed spectrum.
    def partitions(weight, cap):
        if weight == 0:
            yield ()
        for first in range(min(weight, cap), 0, -1):
            for tail in partitions(weight-first, first):
                yield (first,)+tail

    mixed = append_block(F, 3)
    for weight in range(1, 10):
        for parts in partitions(weight, weight):
            check(mixed, parts, 'partition sweep', (1, 3))
    for m in (16, 17, 24, 25):
        check(mixed, (m,), 'long block', (1, 3))
    print('Exact Jordan comparisons passed:', sum(stats.values()))
    for key in sorted(stats):
        print(key, stats[key])
    for key in sorted(coverage):
        print(key, coverage[key])
    print('Extra scalar formula checks passed: 12')
    print('Example: old J4(0), adjoining J3(0), J4(0):',
          jordan(append_block(append_block(seed(4, 0), 3), 4))[0])
    print('Example: old J2(1) + [0], adjoining J5(0):', jordan(append_block(F, 5)))


if __name__ == '__main__':
    main()

"""The worked example of README.md in exact fractions.  Standard library only.

Four compartments, flows 1->2, 1->3, 3->1, 1->4, 4->1, input 1, output 2 (first graph of Example 3.21 of Bortner and Meshkat).
 1. d(L) = 5 + nu(L) for all 16 leak sets.  Lower bound: the rank of the Jacobian at one rational point (a certificate).
    Upper bound: Theorem 2.  nu(L) is found by listing all families of disjoint paths.
 2. Two different sets of rates with leaks at 3 and 4 give the same input-output equation.
 3. With the single leak 3, or with leaks 2 and 3, the rates are locally determined.
With --altered the program counts the leaks that can be reached from an input or output (at most 2), and forgets that
the paths must not share a compartment.  This must be reported as wrong, with exit code 1.
"""
import sys
from fractions import Fraction as Q
from itertools import combinations

V = (1, 2, 3, 4)
E = ((1, 2), (1, 3), (3, 1), (1, 4), (4, 1))
IN, OUT = 1, 2


def matrix(rate, leak):
    A = {(i, j): Q(0) for i in V for j in V}
    for (j, i), x in rate.items():
        A[i, j] += x
        A[j, j] -= x
    for v, x in leak.items():
        A[v, v] -= x
    return A


def det(rows, cols, A):
    """det of (s - A)[rows, cols] as a list of coefficients, constant term at index 0."""
    if not rows:
        return [Q(1)]
    out = [Q(0)] * (len(rows) + 1)
    r = rows[0]
    for k, c in enumerate(cols):
        entry = [-A[r, c], Q(int(r == c))]
        sub = det(rows[1:], cols[:k] + cols[k + 1:], A)
        for a, x in enumerate(entry):
            for b, y in enumerate(sub):
                if x and y:
                    out[a + b] += (-1) ** k * x * y
    return out


def equation(A):
    """Coefficients (constant term first) of det(s - A) and of the signed minor without row IN and column OUT."""
    left = det(V, V, A)
    rows, cols = tuple(v for v in V if v != IN), tuple(v for v in V if v != OUT)
    return left, [(-1) ** (IN + OUT) * x for x in det(rows, cols, A)]


def coefficients(x, L):
    a = matrix(dict(zip(E, x)), dict(zip(L, x[len(E):])))
    left, right = equation(a)
    return left + right


def rank(M):
    M = [r[:] for r in M]
    k = 0
    for c in range(len(M[0])):
        q = next((r for r in range(k, len(M)) if M[r][c]), None)
        if q is None:
            continue
        M[k], M[q] = M[q], M[k]
        for r in range(k + 1, len(M)):
            f = M[r][c] / M[k][c]
            M[r] = [x - f * y for x, y in zip(M[r], M[k])]
        k += 1
    return k


def jacobian_rank(L):
    """Exact rank at one rational point.  Each coefficient has degree at most 1 in each rate, so a difference is a derivative."""
    x = [Q(v) for v in (2, 3, 5, 7, 11, 13, 17, 19, 23)][:len(E) + len(L)]
    base = coefficients(x, L)
    rows = []
    for k in range(len(x)):
        y = x[:]
        y[k] += 1
        rows.append([b - a for a, b in zip(base, coefficients(y, L))])
    return rank(rows)


def paths(start, L, used):
    if start in used:
        return
    if start in L:
        yield used | {start}
    for j, i in E:
        if j == start:
            yield from paths(i, L, used | {start})


def nu(L):
    one = [set(paths(t, L, frozenset())) for t in (IN, OUT)]
    if any(not a & b for a in one[0] for b in one[1]):
        return 2
    return 1 if one[0] or one[1] else 0


def reachable(L):
    """The altered count: leaks that some path from an input or output reaches, at most |In u Out| = 2 of them."""
    return min(2, sum(1 for v in L if any(True for t in (IN, OUT) for _ in paths(t, {v}, frozenset()))))


# each coefficient is affine in each single rate
for L in [()] + [(v,) for v in V] + [V]:
    x = [Q(v) for v in (2, 3, 5, 7, 11, 13, 17, 19, 23)][:len(E) + len(L)]
    for k in range(len(x)):
        f = []
        for t in (0, 1, 2):
            y = x[:]
            y[k] = Q(t)
            f.append(coefficients(y, L))
        assert all(a - 2 * b + c == 0 for a, b, c in zip(*f))

altered = sys.argv[1:] == ['--altered']
if sys.argv[1:] and not altered:
    sys.exit('usage: example.py [--altered]')

count = reachable if altered else nu
print('|E| = 5, |In u Out| = 2, dimension with all leaks:', jacobian_rank(V))
assert jacobian_rank(V) == 7
wrong = []
table = {}
for r in range(5):
    for L in combinations(V, r):
        d, m = jacobian_rank(L), count(L)
        table[L] = d
        print('leaks', set(L) or '{}', ' rates', 5 + r, ' dimension', d, ' 5 + paths =', 5 + m)
        if d != 5 + m:
            wrong.append(L)
if wrong:
    print('FAIL: the formula is wrong for the leak sets', wrong)
    sys.exit(1)
assert len(table) == 16
assert (table[()], table[3,], table[3, 4], table[2, 3], table[2, 3, 4]) == (5, 6, 6, 7, 7)
good = [L for L in table if len(L) == 2 and table[L] == 7]
assert good == [(1, 2), (2, 3), (2, 4)]                       # the list of identifiable models in Example 3.21
print('identifiable:', [L for L in table if table[L] == 5 + len(L)])

first = matrix({(1, 2): Q(1), (1, 3): Q(1), (3, 1): Q(2), (1, 4): Q(2), (4, 1): Q(1)}, {3: Q(1), 4: Q(3)})
second = matrix({(1, 2): Q(1), (1, 3): Q(2), (3, 1): Q(1), (1, 4): Q(1), (4, 1): Q(2)}, {3: Q(2), 4: Q(2)})
assert first != second
assert equation(first) == equation(second) == ([0, 34, 36, 11, 1], [12, 7, 1, 0])
print("both sets of rates give y'''' + 11 y''' + 36 y'' + 34 y' = u'' + 7 u' + 12 u")
print('OK: worked example')

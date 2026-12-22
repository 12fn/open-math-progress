"""Exact checks of the examples in every-hop.md and random-signals.md.  Python 3 standard library.

Every example consists of a signal x and a matrix H.  We check from the definitions that
all lag sums of H over all sections vanish and that xx* + H is positive definite.  Then we
check the stretching rule that carries the examples to every hop L >= 3.
"""
import json
from fractions import Fraction as Q
from pathlib import Path

here = Path(__file__).resolve().parent


def sections(N, L, W):
    R = -(-(N + W - 1) // L)                       # ceil((N+W-1)/L)
    return [[i for i in range(N) if 0 <= r*L - i < W] for r in range(R)]


def unpack(N, upper):
    it = iter(upper)
    H = [[None]*N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            H[i][j] = next(it)
    assert next(it, None) is None
    return H


def positive_definite(A):
    """Real symmetric matrix of integers.  Fraction-free elimination: the pivots are the
    leading principal minors."""
    A, n, last = [r[:] for r in A], len(A), 1
    assert all(type(v) is int for r in A for v in r)
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
    for k in range(n):
        p = A[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j]*p - A[i][k]*A[k][j])//last
        last = p
    return True


def lag_sums_vanish(N, L, W, H):
    """H real, given on and above the diagonal."""
    return all(sum(H[i][i+d] for i in J if i + d in J) == 0
               for J in sections(N, L, W) for d in range(W))


def real_example(e):
    N, L, W, s, x = e['N'], e['L'], e['W'], e['scale'], e['x']
    H = unpack(N, e['upper'])
    assert len(x) == N and all(x) and any(e['upper'])
    assert lag_sums_vanish(N, L, W, H) and sum(H[i][i] for i in range(N)) == 0
    A = [[s*x[i]*x[j] + H[min(i, j)][max(i, j)] for j in range(N)] for i in range(N)]
    assert positive_definite(A)
    moment = sum(i*H[i][i] for i in range(N))
    assert moment != 0
    print(f'N={N} L={L} W={W}: invisible change, positive definite, scale {s}, '
          f'moment {moment}: PASSED')
    return x, H, s, moment


def complex_example(e):
    N, L, W, q, x = e['N'], e['L'], e['W'], e['q'], e['x']
    H = unpack(N, e['upper'])
    assert all(any(z) for z in x) and all(H[i][i][1] == 0 for i in range(N))
    for c in (0, 1):
        assert lag_sums_vanish(N, L, W, [[h and h[c] for h in r] for r in H])

    def entry(i, j):                               # q^2 (xx* + H)
        (a, b), (c, d) = x[i], x[j]
        h = H[min(i, j)][max(i, j)]
        return a*c + b*d + q*h[0], b*c - a*d + (q*h[1] if i <= j else -q*h[1])
    E = [[entry(i, j) for j in range(N)] for i in range(N)]
    A = [[z[0] for z in r] + [-z[1] for z in r] for r in E]
    A += [[z[1] for z in r] + [z[0] for z in r] for r in E]
    assert positive_definite(A)
    print(f'N={N} L={L} W={W}: complex example, invisible change, positive definite: PASSED')


def group(i, L):
    return -(-i // L)


def stretch(L0, L):
    """k and the stretching condition, or None."""
    for k in range(L//L0, 0, -1):
        if 3*(L - k*L0) < k:
            return k
    return None


def stretched(base, L0, L):
    """Build the stretched example in full and check it exactly."""
    x0, H0, s, _ = base
    k, N, e = stretch(L0, L), 4*L, Q(1)
    used = {k*j: j for j in range(4*L0)}
    while True:
        e /= 2
        H = [[Q(0)]*N for _ in range(N)]
        for i, a in used.items():
            for j, b in used.items():
                if i <= j:
                    H[i][j] = Q(H0[a][b], s)
        for i in set(range(N)) - set(used):
            t = min(j for j in used if group(j, L) == group(i, L))
            H[i][i] += e
            H[t][t] -= e
        x = [x0[used[i]] if i in used else 0 for i in range(N)]
        assert lag_sums_vanish(N, L, 2*L, H)
        m = s*e.denominator
        A = [[int(m*(x[i]*x[j] + H[min(i, j)][max(i, j)])) for j in range(N)] for i in range(N)]
        if positive_definite(A):
            return k, e


if __name__ == '__main__':
    base = {}
    for e in json.loads((here/'more_examples.json').read_text()):
        r = real_example(e)
        if e['N'] == 4*e['L']:
            base[e['L']] = r
    # hop 3: xx^T + H - 4.4 I is positive definite, so a ball of radius 1/10 works
    x, H, s, _ = base[3]
    assert s == 100 and sum(v*v for v in x) == 454 < Q(214, 10)**2 and min(map(abs, x)) >= 1
    assert positive_definite([[s*x[i]*x[j] + H[min(i, j)][max(i, j)] - 440*(i == j)
                               for j in range(12)] for i in range(12)])
    assert 2*Q(214, 10)*Q(1, 10) + Q(1, 100) < Q(44, 10)
    print('hop 3: every complex signal within distance 1/10 has a second solution: PASSED')
    # the tests can fail: an altered entry is seen, and -H is not good enough
    bad = [r[:] for r in H]
    bad[0][1] += 1
    assert not lag_sums_vanish(12, 3, 6, bad)
    assert not positive_definite([[s*x[i]*x[j] - H[min(i, j)][max(i, j)] for j in range(12)]
                                  for i in range(12)])
    c = json.loads((here/'certificate.json').read_text())
    base[4] = real_example(dict(N=16, L=4, W=8, scale=100000, x=c['x'], upper=c['upper']))
    complex_example(json.loads((here/'complex_example.json').read_text()))

    for L0 in base:                                # the rule for groups, from the definition
        for L in range(L0, 201):
            k = stretch(L0, L)
            if k:
                assert all(k*j < 4*L and group(k*j, L) == group(j, L0) for j in range(4*L0))
    cover = {L: [L0 for L0 in sorted(base) if stretch(L0, L)] for L in range(3, 201)}
    assert all(cover.values())
    assert all(stretch(3, L) for L in range(21, 201))
    print('hops 3 to 20 and the examples that reach them:',
          ', '.join(f'{L} from {cover[L][0]}' for L in range(3, 21)))
    for L0, L in ((3, 6), (3, 13), (4, 17), (3, 19)):
        k, e = stretched(base[L0], L0, L)
        print(f'hop {L} built in full from hop {L0} with k={k}, epsilon={e}: PASSED')
    print('every hop from 3 on is reached: PASSED (from 21 on by hop 3 alone, see every-hop.md)')

"""An exact example of section 5 of proof.md at N = M = 16, L = 4, W = 8.

A window with rational entries close to 1, the signal x of Theorem 1, and a positive definite
matrix with the same data and strictly smaller trace.  Python 3 standard library only.
"""
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

N, L, W = 16, 4, 8
data = json.loads(Path(__file__).with_name('certificate.json').read_text())
x, it = data['x'], iter(data['upper'])
H = [[Q(0)]*N for _ in range(N)]
for i in range(N):
    for j in range(i, N):
        H[i][j] = H[j][i] = Q(next(it), 100000)

q = [-(-i // L) for i in range(N)]
s = [q[i]*L - i for i in range(N)]

# b must satisfy sum (-1)^q_i b_{s_i} H_ii = 0.  Two entries are free, the others zero.
c = [sum((-1)**q[i]*H[i][i] for i in range(N) if s[i] == k) for k in range(L)]
u, v = [k for k in range(L) if c[k]][:2]
b = [Q(0)]*L
top = max(abs(c[u]), abs(c[v]))
b[u], b[v] = c[v]/top, -c[u]/top
assert sum((-1)**q[i]*b[s[i]]*H[i][i] for i in range(N)) == 0 and len(set(b)) > 1


def root(a):                              # rational, error below 10^-15
    return Q(isqrt(int(a*10**30)), 10**15)


def solve(A, y):
    n = len(A)
    A = [list(r) + [z] for r, z in zip(A, y)]
    for k in range(n):
        p = next(i for i in range(k, n) if A[i][k])
        A[k], A[p] = A[p], A[k]
        A[k] = [a/A[k][k] for a in A[k]]
        for i in range(n):
            if i != k and A[i][k]:
                A[i] = [a - A[i][k]*c for a, c in zip(A[i], A[k])]
    return [r[n] for r in A]


def pivots(A):
    out = []
    while A:
        p = A[0][0]
        if p <= 0:
            return None
        out.append(p)
        A = [[a - r[0]*c/p for a, c in zip(r[1:], A[0][1:])] for r in A[1:]]
    return out


def attempt(t):
    w = [root(1 + t*(k + b[k])) for k in range(L)] + [root(1 + t*(k - b[k])) for k in range(L)]
    J = [[i for i in range(N) if 0 <= r*L - i < W] for r in range(6)]
    K = [row[:] for row in H]
    for d in range(W):                    # smallest change of the d-th diagonal that fits w
        rows = []
        for r in range(6):
            row = [w[r*L-i]*w[r*L-i-d] if i in J[r] and i + d in J[r] else Q(0)
                   for i in range(N - d)]
            if any(row):
                rows.append(row)
        h = [H[i][i+d] for i in range(N - d)]
        gram = [[sum(a*c for a, c in zip(r1, r2)) for r2 in rows] for r1 in rows]
        m = solve(gram, [-sum(a*c for a, c in zip(r, h)) for r in rows])
        for i in range(N - d):
            K[i][i+d] = K[i+d][i] = h[i] + sum(m[k]*rows[k][i] for k in range(len(rows)))
    for r in range(6):                    # all lag sums vanish exactly
        for d in range(W):
            assert sum(w[r*L-i]*w[r*L-i-d]*K[i][i+d] for i in J[r] if i + d in J[r]) == 0
    p = pivots([[x[i]*x[j] + K[i][j] for j in range(N)] for i in range(N)])
    return w, sum(K[i][i] for i in range(N)), p


t = Q(1, 1000)
w, trace, p = attempt(t)
assert p and len(p) == N and trace < 0
print('window', [f'{float(a):.6f}' for a in w])
print(f'largest distance of a window entry from 1: {float(max(abs(a-1) for a in w)):.6f}')
print(f'trace of the competitor minus true trace: {float(trace):.6f} (true trace {sum(a*a for a in x)})')
print('competitor positive definite, same data, strictly smaller trace: PASSED (exact)')

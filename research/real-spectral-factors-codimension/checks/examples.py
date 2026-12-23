"""The examples of the page, exactly.  Standard library only."""
from fractions import Fraction as F
from poly import matmul, mul, transpose, trim

def gram(R, Q):                             # X = R + iQ; returns X^H X = real part, imaginary part
    a, b = matmul(transpose(R), R), matmul(transpose(Q), Q)
    c, d = matmul(transpose(R), Q), matmul(transpose(Q), R)
    comb = lambda A, B, s: [[trim([(x[k] if k < len(x) else 0) + s * (y[k] if k < len(y) else 0)
                                   for k in range(max(len(x), len(y)))]) for x, y in zip(r, q)] for r, q in zip(A, B)]
    return comb(a, b, 1), comb(c, d, -1)

def w_list(R, Q, P):
    """d = N = 1: the numbers W_1, ..., W_2P of the source, from Q = (W_1 t + W_2 t^2 + ...) R."""
    R, Q = (R + [0] * 2 * P)[:2 * P + 1], (Q + [0] * 2 * P)[:2 * P + 1]
    W = [F(0)]
    for k in range(1, 2 * P + 1):
        W.append((F(Q[k]) - sum(W[j] * R[k - j] for j in range(1, k))) / R[0])
    return W[1:]

# 1 + t^2 has two factors in the source's normal form, with different parameters.
assert gram([[[1]]], [[[0, 1]]]) == gram([[[1]]], [[[0, -1]]]) == ([[[1, 0, 1]]], [[[0]]])
assert w_list([1], [0, 1], 1) == [1, 0] and w_list([1], [0, -1], 1) == [-1, 0]
# (1 + t^2)^2 has the real factor 1 + t^2 and the factor (1 + it)^2 = 1 - t^2 + 2it.
assert gram([[[1, 0, 1]]], [[[0]]]) == gram([[[1, 0, -1]]], [[[0, 2]]]) == ([[[1, 0, 2, 0, 1]]], [[[0]]])
assert w_list([1, 0, 1], [0], 2) == [0] * 4 and any(w_list([1, 0, -1], [0, 2], 2))
print("1 + t^2 and (1 + t^2)^2: two factors each, with different parameters")

# With one more row there is a real factor: 1 + t^2 = 1^2 + t^2.
assert gram([[[1]], [[0, 1]]], [[[0]], [[0]]])[0] == [[[1, 0, 1]]]

# An explicit G without a real factor for every N >= d + 1, P >= 1 (section 3 of the proof).
for d in (1, 2, 3):
    for N in (d + 1, d + 2):
        for P in (1, 2):
            e = [P] * (d - 1) + [P - 1]
            V = [[[0] for _ in range(N)] for _ in range(d)]
            for i in range(d):
                V[i][i] = [0] * e[i] + [1]
                V[i][i + 1] = [1]
            S = [[[int(i == j)] for j in range(d)] for i in range(d)]
            S[-1][-1] = [1, 0, 1]
            G = [[trim(x) for x in row] for row in matmul(transpose(V), matmul(S, V))]
            Q = [[[0] for _ in range(N)] for _ in range(d)]
            Q[-1] = [mul([0, 1], x) for x in V[-1]]             # X = diag(1, ..., 1, 1 + it) V
            real, imag = gram(V, Q)
            assert real == G and all(x == [0] for row in imag for x in row)
            assert max(len(x) - 1 for row in G for x in row) == 2 * P
print("X = diag(1, ..., 1, 1 + it) V: real Gram matrix with det S = 1 + t^2, for 12 choices of d, N, P")

# The count in the README: d = 1, N = 3, P = 1.  Six numbers for three points, 3 + 3 - 1 = 5 for the others.
assert 3 * 2 == 6 and 3 + 3 - 1 == 6 - (3 - 1 - 1)

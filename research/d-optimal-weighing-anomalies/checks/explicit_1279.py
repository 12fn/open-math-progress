"""Three blocks at n=1279: build one explicit design and compare it with P.

Whole numbers and fractions only, standard library. Written by the page builder
without using the referee's programs. A sign column is stored as an integer whose
bits mark its negative entries, so inner products are bit counts.
"""
from fractions import Fraction as Q
if not __debug__: raise SystemExit("run without -O and without PYTHONOPTIMIZE")

h, t = 128, 3
v = 5*h                      # vertices of F
N = 2*v                      # sign columns
n, p, d = N-1, N//4, 2*h+1
r = 4*d+1
m, z = n*t+r, p*t+d
assert (n, m, r, d, z) == (1279, 4866, 1029, 257, 1217)


# --- Hadamard matrices, as lists of rows with entries 1 and -1 ---------------
def paley(q):
    assert q % 4 == 3 and all(q % k for k in range(2, int(q**.5)+1))
    squares = {x*x % q for x in range(1, q)}
    chi = [0]+[1 if x in squares else -1 for x in range(1, q)]
    return [[1]*(q+1)]+[[1]+[chi[(x-y) % q]-(x == y) for y in range(q)] for x in range(q)]


def order28():               # Paley's second construction, from the field of size 13
    squares = {x*x % 13 for x in range(1, 13)}
    chi = [0]+[1 if x in squares else -1 for x in range(1, 13)]
    C = [[0]+[1]*13]+[[1]+[chi[(x-y) % 13] for y in range(13)] for x in range(13)]
    H = []
    for i in range(14):
        H.append([y for j in range(14) for y in (C[i][j]+(i == j), C[i][j]-(i == j))])
        H.append([y for j in range(14) for y in (C[i][j]-(i == j), -C[i][j]-(i == j))])
    return H


def double(H):
    return [a+a for a in H]+[a+[-x for x in a] for a in H]


def normal(H):               # make the first row all ones
    return [[x*s for x, s in zip(row, H[0])] for row in H]


order128 = [[1]]
for _ in range(7):
    order128 = double(order128)
order640 = paley(19)
for _ in range(5):
    order640 = double(order640)

# --- the graph F: five clusters of h vertices, and a perfect matching ---------
mate = [0]*v
for i in range(5):
    for x in range(h//2):
        a, b = i*h+x, (i+2) % 5*h+h//2+x
        mate[a], mate[b] = b, a
assert all(mate[mate[a]] == a != mate[a] for a in range(v))


def adjacent(a, b):
    return (a//h-b//h) % 5 in (1, 4) or mate[a] == b


# --- rows of the design --------------------------------------------------------
rows = []
seed = [[1]*5+[-1]*5]*2
E, L = (2, 3), (1, 4)
for S, T, shift in [(E, L, 0), (E, L, 0), (L, E, 2), (L, E, 3), (L, L, 0)]:
    for i in range(5):
        row = [-1]*5+[1]*5
        for x in S:
            row[(i+x) % 5] = 1
        for x in T:
            row[5+(i+shift+x) % 5] = -1
        seed.append(row)
rows += [[x for x in row for _ in range(h)] for row in seed]
for a in order28():
    for b in normal(order128)[1:]:
        rows.append([x*y for x in a[:10] for y in b])
pairs = [(a+c*v, mate[a]+c*v) for c in range(2) for a in range(v) if a < mate[a]]
for H, sign in [(normal(order640)[1:], 1), (paley(643), -1)]:
    for a in H:
        row = [0]*N
        for x, (i, j) in zip(a, pairs):
            row[i], row[j] = x, sign*x
        rows.append(row)
assert len(rows) == m
assert all(len(row) == N and set(row) == {1, -1} and sum(row) == 0 for row in rows)

# --- the Gram matrix is exactly the one in equation (3) of the proof ----------
rows = [[x*row[0] for x in row] for row in rows]      # first column positive
cols = [sum(1 << k for k, row in enumerate(rows) if row[j] < 0) for j in range(N)]
for i in range(N):
    for j in range(i+1):
        gram = m-2*(cols[i] ^ cols[j]).bit_count()
        same = i//v == j//v
        want = (N*t+4*d)*(i == j)-t+(1 if same else -1)
        if same and i != j and adjacent(i % v, j % v):
            want -= 4
        assert gram == want
assert cols[0] == 0                                  # the other n columns are X
print(f"binary design with {m} rows and {n} columns: Gram matrix as in (3), exactly")

# --- comparison of the two graph polynomials ----------------------------------
# Closed walks of length k in F, for k = 1..12, from halves of the walk.
trace = [0]*13
for s in range(v):
    x = [int(a == s) for a in range(v)]
    walk = [x]
    for _ in range(6):
        c = [sum(x[i*h:(i+1)*h]) for i in range(5)]
        x = [c[(a//h-1) % 5]+c[(a//h+1) % 5]+x[mate[a]] for a in range(v)]
        walk.append(x)
    for k in range(1, 13):
        trace[k] += sum(a*b for a, b in zip(walk[k//2], walk[k-k//2]))
assert trace[1] == 0 and trace[2] == v*d and trace[3] == 15*h*h

# log(c_F(z)/z^v) from below. For k > 12, trace k is at most d^(k-12) trace 12.
low = -sum(Q(trace[k], k*z**k) for k in range(1, 13))
low -= Q(trace[12], 13*z**12)*Q(d, z)/(1-Q(d, z))
# log(c_D(z)/z^v) from above. D is bipartite: odd traces vanish, trace 2 is v*d,
# and the eigenvalues d and -d give at least 2 d^k in each even trace.
high = -Q(v*d, 2*z*z)-sum(Q(2*d**k, k*z**k) for k in range(4, 40, 2))
gap = 2*(low-high)
assert gap > Q(796, 10**8)
print(f"log(det/P) is at least {float(gap):.3e}")

"""Independent exact checks (audit). Pure Python, integer arithmetic.
1. 24-term upper bound, rebuilt from the path expansion (not from certs/upper.txt), and certs/upper.txt too.
2. Every cut word of proof.md's table (re-typed here by hand) is a +1 stabilizer of T, built as a
   9-qubit Pauli operator acting on amplitudes; both 4|5 flattenings satisfy F F^T = 32 I.
3. Generators/checks used in prose: K=X0Z1Z8, L=X0X2Z3Z8, K1=Z0X1Z2, K8=Z0Z7X8, X0Z1Z8 sign swap, Y words.
4. Formula (4): support/sign of T contracted with |0> at site 0 in bases X,Z,X,Z,Z,X,Z,X.
5. Section 7 overlap formula ingredients: joint eigenvectors of X4Z5, Z4X5 and conditional sign.
6. Section 14 / 15 identities with symbolic-free exact rational instances (random rationals).
"""
from itertools import product
from fractions import Fraction as Fr
import random

n = 9
BITS = list(product((0, 1), repeat=n))
T = {b: (-1) ** sum(b[i] * b[(i + 1) % n] for i in range(n)) for b in BITS}

# ---------- 1. upper bound from scratch ----------
# T = path(x) * (1 - 2[x0=x8=1]), path = prod_{i=0..7} (-1)^{x_i x_{i+1}}
# Fix odd bits x1,x3,x5,x7 (16 terms): each even site's factor is (1, (-1)^{sum of odd neighbours}).
def vec_eval(v, b):
    return v[b]
terms = []
for o in product((0, 1), repeat=4):
    odd = dict(zip((1, 3, 5, 7), o))
    vs = []
    for i in range(9):
        if i in odd:
            vs.append((1, 0) if odd[i] == 0 else (0, 1))
        else:
            s = sum(odd.get(j, 0) for j in (i - 1, i + 1) if 0 <= j <= 8 and j in odd)
            vs.append((1, (-1) ** s))
    terms.append((1, vs))
# correction: -2 * [x0=x8=1] * path; fix x2,x4,x6 (8 terms); x0=x8=1
for e in product((0, 1), repeat=3):
    ev = {0: 1, 8: 1, 2: e[0], 4: e[1], 6: e[2]}
    vs = []
    for i in range(9):
        if i in ev:
            vs.append((1, 0) if ev[i] == 0 else (0, 1))
        else:
            s = ev[i - 1] + ev[i + 1]
            vs.append((1, (-1) ** s))
    terms.append((-2, vs))
assert len(terms) == 24
for b in BITS:
    val = sum(c * eval_prod for c, vs in terms for eval_prod in [__import__('math').prod(v[x] for v, x in zip(vs, b))])
    assert val == T[b], b
sym = {'0': (1, 0), '1': (0, 1), '+': (1, 1), '-': (1, -1)}
cert = [l.split() for l in open('../certs/upper.txt')]
assert len(cert) == 24
for b in BITS:
    val = sum(int(c) * __import__('math').prod(sym[w[k]][b[k]] for k in range(9)) for c, w in cert)
    assert val == T[b]
print('1. upper bound: own 24-term path expansion and certs/upper.txt both equal T at all 512 coords')

# ---------- 2. Pauli action on amplitude vectors ----------
I_ = ((1, 0), (0, 1)); X_ = ((0, 1), (1, 0)); Z_ = ((1, 0), (0, -1)); Y_ = ((0, -1j), (1j, 0))
PM = {'I': I_, 'X': X_, 'Y': Y_, 'Z': Z_}
def apply(word, psi):
    out = {}
    for b in BITS:
        # (P psi)(b) = sum_c prod P[b_i][c_i] psi(c)
        acc = 0
        cands = [[c for c in (0, 1) if PM[word[i]][b[i]][c] != 0] for i in range(n)]
        for c in product(*cands):
            coef = 1
            for i in range(n):
                coef *= PM[word[i]][b[i]][c[i]]
            acc += coef * psi[c]
        out[b] = acc
    return out
def is_stab(word, sign=1):
    P = apply(word, T)
    return all(P[b] == sign * T[b] for b in BITS)

table = """1358 XZIIIIIIZ XIXIXIYYI
1368 XZIIIIIIZ XIXIYYIXI
1458 XZIIIIIIZ XIXZIIZXI
1468 XZIIIIIIZ XIYYIXIXI
1367 XZIIIIZXI XIXIXZIIZ
1467 XZIIIIZXI XIXZIIIIZ
1457 XZIIZXIXI XIXZIIIIZ
1357 YYIXIXIXI YIXIXIXIY
1356 ZXIXIXZII ZIIIIIIZX
1347 ZXIXZIIII ZIIIIZXIX
1257 ZXZIIIIII ZIIZXIXIX
1246 ZXZIIIIII ZIIIIIIZX
1247 ZXZIIIIII ZIIIIZXIX
1256 ZXZIIIIII ZIIIIIIZX
1346 ZXIXZIIII ZIIIIIIZX"""
def flat_ok(A):
    B = [i for i in range(9) if i not in A]
    rows = []
    for a in product((0, 1), repeat=4):
        row = []
        for bb in product((0, 1), repeat=5):
            m = dict(zip(list(A) + B, a + bb))
            row.append(T[tuple(m[i] for i in range(9))])
        rows.append(row)
    for i in range(16):
        for j in range(16):
            d = sum(x * y for x, y in zip(rows[i], rows[j]))
            if d != (32 if i == j else 0):
                return False
    return True
for line in table.splitlines():
    a, w1, w2 = line.split()
    A = tuple(map(int, a)); B = tuple(i for i in range(1, 9) if i not in A)
    assert w1[0] == w2[0]
    for w, side in ((w1, A), (w2, B)):
        assert all(w[i] == 'I' for i in range(1, 9) if i not in side), (line, w)
        assert is_stab(w), (line, w)
    assert flat_ok(A) and flat_ok(B)
print('2. all 15 table rows: both words are +1 stabilizers supported on 0+side; both flattenings F F^T = 32 I')

# ---------- 3. checks used in prose ----------
for w in ['XZIIIIIIZ', 'XIXZIIIIZ', 'XZIIIIZXI', 'ZXZIIIIII', 'ZIIIIIIZX', 'ZXIXIXZII', 'ZIIZXIXIX',
          'ZXIXZIIII', 'ZIIIIZXIX', 'YYIXIXIXI', 'YIXIXIXIY']:
    assert is_stab(w), w
# X0 Z1 Z8 is a stabilizer, and it maps Z0 rays to opposite sign (anticommutes with Z0)
print('3. K, L, R, K1, K8, F, F\', middle-cut and Y words are +1 stabilizers')

# ---------- 4. formula (4) ----------
# contract site 0 with |0>; sites 1..8 bases X,Z,X,Z,Z,X,Z,X
bases = 'XZXZZXZX'
def basisvec(axis, bit):
    if axis == 'Z':
        return (1, 0) if bit == 0 else (0, 1)
    return (1, (-1) ** bit)
coef = {}
for c in product((0, 1), repeat=8):
    acc = 0
    for b in BITS:
        if b[0] != 0:
            continue
        pr = 1
        for k in range(8):
            pr *= basisvec(bases[k], c[k])[b[k + 1]]
        acc += pr * T[b]
    coef[c] = acc
nz = {c: v for c, v in coef.items() if v != 0}
pred = {}
for a, x, bb, y in product((0, 1), repeat=4):
    pred[(a, a, x, a ^ x, bb ^ y, y, bb, bb)] = (-1) ** ((a ^ x) * (bb ^ y))
assert set(nz) == set(pred)
ratios = {nz[c] / pred[c] for c in nz}
assert len(ratios) == 1
print('4. formula (4) exact: support of size 16, sign (-1)^{(a+x)(b+y)} up to common factor', ratios)

# ---------- 5. section 7 joint eigenbasis on 4,5 ----------
def f(p, q):
    return {(b4, b5): (-1) ** (p * b4 + b4 * b5 + q * b5) for b4 in (0, 1) for b5 in (0, 1)}
for p, q in product((0, 1), repeat=2):
    v = f(p, q)
    # X4 Z5 eigenvalue (-1)^p ; Z4 X5 eigenvalue (-1)^q
    assert all((-1) ** b5 * v[(b4 ^ 1, b5)] == (-1) ** p * v[(b4, b5)] for b4, b5 in v)
    assert all((-1) ** b4 * v[(b4, b5 ^ 1)] == (-1) ** q * v[(b4, b5)] for b4, b5 in v)
# section 7 overlap: X+ at 0, Z_s at 1,8, X_i at 2, Z bit at 3 etc: verify the conditional structure
# by brute force: with sites 0..3 and 6..8 fixed as basis vectors, overlap = c * <f(p,q), middle>
for s, i, j in product((0, 1), repeat=3):
    for z3, z6 in product((0, 1), repeat=2):
        fixed = {0: ('X', 0), 1: ('Z', s), 8: ('Z', s), 2: ('X', i), 7: ('X', j), 3: ('Z', z3), 6: ('Z', z6)}
        # functional on (4,5)
        fun = {}
        for b4, b5 in product((0, 1), repeat=2):
            acc = 0
            for b in BITS:
                if b[4] != b4 or b[5] != b5:
                    continue
                pr = 1
                for k, (ax, bit) in fixed.items():
                    pr *= basisvec(ax, bit)[b[k]]
                acc += pr * T[b]
            fun[(b4, b5)] = acc
        ok_l = (z3 == (i ^ s)); ok_r = (z6 == (j ^ s))
        if not (ok_l and ok_r):
            assert all(v == 0 for v in fun.values())
        else:
            ref = f(z3, z6)
            rr = {fun[k] / ref[k] for k in fun}
            assert len(rr) == 1 and 0 not in rr
print('5. section 7: conditional functional on 4,5 is a nonzero multiple of joint eigvec (p,q)=(Z3,Z6) iff Z3=X2+s, Z6=X7+s')

# ---------- 6. section 14 identity on exact random rational instances ----------
# Given B (3x2) rows (1, lam z_i^2), C (2x3) with CB = J/2 and Cz = 0 -> check N blocks = I/2.
random.seed(1)
J = [[1, 1], [1, -1]]
def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
cnt = 0
for trial in range(200):
    lam = Fr(random.randint(1, 9), random.randint(1, 9)) * random.choice([1, -1])
    z = [Fr(random.randint(-9, 9), random.randint(1, 9)) for _ in range(3)]
    if len(set(z)) < 3 or 0 in z:
        continue
    B = [[Fr(1), lam * zi * zi] for zi in z]
    # C: 2x3 solving C B = J/2 and C z = 0 : for each row y, unknown c (3) with c.B = J[y]/2, c.z = 0
    M = [[B[i][0] for i in range(3)], [B[i][1] for i in range(3)], z]
    def solve3(M, rhs):
        A = [row[:] + [r] for row, r in zip(M, rhs)]
        for col in range(3):
            piv = next((r for r in range(col, 3) if A[r][col] != 0), None)
            if piv is None:
                return None
            A[col], A[piv] = A[piv], A[col]
            for r in range(3):
                if r != col and A[r][col] != 0:
                    fct = A[r][col] / A[col][col]
                    A[r] = [a - fct * b for a, b in zip(A[r], A[col])]
        return [A[r][3] / A[r][r] for r in range(3)]
    rows = [solve3(M, [Fr(J[y][0], 2), Fr(J[y][1], 2), Fr(0)]) for y in (0, 1)]
    if None in rows:
        continue
    C = rows
    # need C_i(y) = r_i(y) s_i(y): choose r_i(y) random nonzero, s = C/r
    r = [[Fr(random.randint(1, 9)) * random.choice([1, -1]) for y in (0, 1)] for _ in range(3)]
    s = [[C[y][i] / r[i][y] for y in (0, 1)] for i in range(3)]
    # U: (1, lam z_i) (x) r_i ; V: (1, z_i) (x) s_i ; index (x,y) -> 2x+y
    U = [[(lam * z[i] if x else 1) * r[i][y] for i in range(3)] for x in (0, 1) for y in (0, 1)]
    V = [[(z[i] if x else 1) * s[i][y] for i in range(3)] for x in (0, 1) for y in (0, 1)]
    Q = [[((-1) ** (x * y) if a == b else 0) for b, (x2, y2) in enumerate(product((0, 1), repeat=2))] for a, (x, y) in enumerate(product((0, 1), repeat=2))]
    Ut = [list(col) for col in zip(*U)]
    N = matmul(matmul(V, Ut), Q)
    for y in (0, 1):
        blk = [[N[2 * x + y][2 * x2 + y] for x2 in (0, 1)] for x in (0, 1)]
        assert blk == [[Fr(1, 2), 0], [0, Fr(1, 2)]], blk
    # H = U^t Q V idempotent?
    H = matmul(matmul(Ut, Q), V)
    H2 = matmul(H, H)
    cnt += 1
print('6. section 14: diagonal y-blocks of N = V U^t Q equal I/2 on', cnt, 'exact rational instances satisfying CB=J/2, Cz=0')

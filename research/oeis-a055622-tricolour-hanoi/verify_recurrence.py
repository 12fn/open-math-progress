#!/usr/bin/env python3
"""Exact (integer) verification of the algebraic steps of proof.md.

 (A) The identities used in the proof of Proposition 3 for the type 11N
     (formal linear algebra over the symbols [type]_level).
 (B) Theorem 4: with x_k the vector of the eleven quantities of Proposition 3 and
     x~_k = (x_k, 1), x~_{k+1} = Mt x~_k for k >= 1.  We check the exact identity
     e_NNN^T p(Mt) = -8 (e_NNN - 2 e_1NN + e_11N)^T  (used in the text), and also,
     as an independent route, that this row vector annihilates x~_1 .. x~_12, where
     p(z) = z^10 - z^9 - 2z^8 - 7z^7 + 5z^6 + 8z^5 + 14z^4 - 2z^3 - 4z^2 - 4z - 8,
     which by Cayley-Hamilton (dimension 12) gives p(E) a = 0 for all n >= 1.
 (C) The sequence produced by the system equals the 29 OEIS terms; the OEIS g.f.
     denominator equals the reciprocal of p and its numerator is right.
Pure Python, exact integers, runs in well under a second.
"""
from collections import Counter
from linear_system import RULES, ORDER

OEIS = [1,3,7,19,43,99,235,535,1239,2879,6619,15323,35451,81823,189263,437543,1011059,2337731,5403987,12491223,28877687,66755519,154315883,356738411,824668747,1906384015,4407016991,10187707927,23550975203]
REC = [1, 2, 7, -5, -8, -14, 2, 4, 4, 8]          # a(n) = sum REC[i-1] * a(n-i)

# ---------- (A) formal identities ----------
def expand(form, names):
    """form: Counter over type names plus key 1 (constant).  Replace every listed
    name by its Proposition-3 rule (one level down)."""
    out = Counter()
    for t, c in form.items():
        if t != 1 and t in names:
            const, subs, _ = RULES[t]
            out[1] += c * const
            for s in subs: out[s] += c
        else:
            out[t] += c
    return Counter({t: c for t, c in out.items() if c})

# W_k(11N) = V - D = 1 + 2[12N] + [221] - 2[1N2]           (level k-1)
W = Counter({1: 1, '12N': 2, '221': 1, '1N2': -2})
W2 = expand(W, {'12N', '221', '1N2'})                       # level k-2
assert W2 == Counter({'1N2': 2, '2N1': -2}), W2
# y_i = [1N2] - [2N1] (level i) -> level i-1 -> level i-2
y = Counter({'1N2': 1, '2N1': -1})
y1 = expand(y, {'1N2', '2N1'})
assert y1 == Counter({1: 1, '1N0': 1, '2N1': 1, '12N': -1}), y1
y2 = expand(y1, {'1N0', '2N1', '12N'})
assert y2 == Counter({1: 2, '11N': 1, '112': 1, '12N': 1, '120': 1, '1N0': -1, '1N2': -1}), y2
print('(A) identities for W_k(11N) and y_i verified')

# ---------- (B) the linear system and the recurrence ----------
n = len(ORDER); idx = {t: i for i, t in enumerate(ORDER)}
Mt = [[0] * (n + 1) for _ in range(n + 1)]
for t in ORDER:
    const, subs, _ = RULES[t]
    for s in subs: Mt[idx[t]][idx[s]] += 1
    Mt[idx[t]][n] = const
Mt[n][n] = 1

def matvec(M, v): return [sum(a * b for a, b in zip(row, v)) for row in M]
def vecmat(v, M): return [sum(v[i] * M[i][j] for i in range(len(v))) for j in range(len(M[0]))]

# x~_1: every C_1 equals 1 (one move of disk 1), proved in the text.
x = [1] * n + [1]
xs = [None, x]
for k in range(2, 80):
    x = matvec(Mt, x); xs.append(x)
a = [None] + [xs[k][idx['NNN']] for k in range(1, 80)]
assert a[1:30] == OEIS
print('(C1) linear system reproduces the 29 OEIS terms')

# row vector w = e^T p(Mt) = e^T (Mt^10 - sum REC[i-1] Mt^(10-i))
e = [0] * (n + 1); e[idx['NNN']] = 1
pows = [e]
for i in range(10): pows.append(vecmat(pows[-1], Mt))        # e^T Mt^i
w = [pows[10][j] - sum(REC[i - 1] * pows[10 - i][j] for i in range(1, 11)) for j in range(n + 1)]
print('    e^T p(Mt) =', w)
assert ORDER[:3] == ['NNN', '1NN', '11N'] and w == [-8, 16, -8] + [0] * (n - 2)
print('(B0) e^T p(Mt) = -8 (e_NNN - 2 e_1NN + e_11N)^T   [the identity used in Theorem 4]')
for k in range(1, 13):
    assert sum(wi * xi for wi, xi in zip(w, xs[k])) == 0, k
print('(B) e^T p(Mt) x~_k = 0 for k = 1..12  =>  recurrence holds for every n >= 11')
for m in range(11, 80):
    assert a[m] == sum(REC[i - 1] * a[m - i] for i in range(1, 11))
print('    (sanity) recurrence checked numerically for n = 11..79')

# ---------- (C) generating function ----------
def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, x_ in enumerate(p):
        for j, y_ in enumerate(q): r[i + j] += x_ * y_
    return r
den = pmul(pmul([1, -1], [-1, 0, 0, 3, 0, 2]), [-1, 0, 2, 6, 4])   # (1-x)(2x^5+3x^3-1)(4x^4+6x^3+2x^2-1)
assert den == [1] + [-c for c in REC], den
num = [0, 1, 2, 2, -1, -6, -8, -10, -8, -4]
series = [0] + a[1:40]
prod = pmul(den, series)[:11]
assert prod[:10] == num and prod[10] == 0, prod
print('(C2) g.f. x(1+2x+2x^2-x^3-6x^4-8x^5-10x^6-8x^7-4x^8)/((1-x)(2x^5+3x^3-1)(4x^4+6x^3+2x^2-1)) confirmed')
print('ALL ALGEBRAIC CHECKS PASSED')

#!/usr/bin/env python3
"""check_thmA.py MMAX : exact-rational check of every step of the proof of Theorem A
(lemmaX/proof.md, Section 2) along ALL words of length <= M over {A,B,C}, for all n in
[ceil(5.6*2^M), 7*2^M] when M <= 5 and a sample of n otherwise.  Asserts: tracked form
(Lemma A1), window for D = theta - alpha_k (Lemma A2), and the strict inequalities x < P < Q."""
import sys
from fractions import Fraction as F
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
def alpha(k):
    if k == 0: return F(5, 14)
    return [F(1, 7), F(2, 7), F(3, 7)][k % 3]
def window(k):
    if k == 0: return (F(-5, 14), F(9, 14))
    if k % 3 == 2: return (-F(5, 14) * 2**k, F(9, 14) * 2**k)
    return (-F(9, 14) * 2**k, F(5, 14) * 2**k)
nwords = 0
def rec(n, M, j, k, th, st):
    global nwords
    nwords += 1
    x, P, Q = st
    a = alpha(k)
    assert x == 2**j and P == a * n - th * x and Q == (1 - a) * n - (1 - th) * x, (n, M, j, k)
    lo, hi = window(k)
    assert lo <= th - a <= hi, (n, M, j, k, th)
    assert 0 < x < P < Q, (n, M, j, k, st)
    if j + k == M: return
    rec(n, M, j + 1, k, (th + 1) / 2, (2 * x, P - x, Q))
    rec(n, M, j + 1, k, th / 2, (2 * x, P, Q - x))
    if a == F(1, 7): rec(n, M, j, k + 1, 2 * th, (x, 2 * P, Q - P))
    else:            rec(n, M, j, k + 1, 1 - 2 * th, (x, Q - P, 2 * P))
for M in range(0, MMAX + 1):
    U = 2**M; lo = -((-28 * U) // 5)
    ns = list(range(lo, 7 * U + 1)) if M <= 5 else sorted(set(list(range(lo, lo + 30)) + list(range(lo, 7 * U, max(1, U // 8 + 1))) + [6 * U, 6 * U + 1, 7 * U]))
    for n in ns:
        P0 = (5 * n) // 14
        rec(n, M, 0, 0, F(5 * n, 14) - P0, (1, P0, n - 1 - P0))
    print("M=%d: %d sums checked, cumulative words %d, all assertions passed" % (M, len(ns), nwords), flush=True)

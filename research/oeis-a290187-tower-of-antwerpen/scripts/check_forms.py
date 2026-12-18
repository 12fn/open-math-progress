# Sanity check, independent of certify.py's shortest-path code: iterate Phi (phi.py) numerically from the
# BFS table F_1 (data/F1_1.txt, produced by bfs.c) and compare every entry with the closed forms in
# data/forms.txt for 2 <= m <= MMAX.  (Not part of the proof; the proof is certify.py.)
import sys
from fractions import Fraction as Fr
from phi import *
MMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
T = read_types("../data/types1.txt")
_, names, M = load("../data/F1_1.txt")
L = {(names[i], names[j]): M[i][j] for i in range(len(names)) for j in range(len(names))}
P = {}
for line in open("../data/forms.txt"):
    if line.startswith("#"): continue
    s, t, a, b, c = line.split(); P[(s, t)] = (Fr(a), Fr(b), Fr(c))
for m in range(2, MMAX + 1):
    L = phi(T, L)
    bad = [k for k in L if L[k] != P[k][0] * 2**m + P[k][1] * m + P[k][2]]
    assert not bad, (m, bad[:3])
print("Phi^(m-1)(F_1) = P(m) for all 529 entries, 2 <= m <= %d;  I->G at m=%d: %d" % (MMAX, MMAX, L[("I", "G")]))

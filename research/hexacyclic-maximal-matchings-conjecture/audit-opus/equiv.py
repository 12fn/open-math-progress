"""Exact proof that tr(M8(w)) == tr(M9_paper(w)) for EVERY word w over {A,B,C} (any length),
via Schuetzenberger/Tzeng equivalence of weighted automata: span of reachable (Y8,Y9) pairs,
starting at all one-letter words, under right multiplication; check tr(Y8)-tr(Y9)=0 on a basis of that span."""
import sys
from fractions import Fraction
sys.argv = ['x']
import numpy as np
import importlib.util
from audit import PM, x
import lemmas_core as L8
PI = {k: np.array([[int(e.subs(x, 1)) for e in r] for r in M.tolist()], dtype=object) for k, M in PM.items()}

def flat(Y8, Y9):
    return [Fraction(int(v)) for v in list(Y8.flatten()) + list(Y9.flatten())]

basis = []  # list of (pivot, vec)
def reduce(v):
    v = v[:]
    for p, b in basis:
        if v[p] != 0:
            f = v[p] / b[p]
            v = [a - f * c for a, c in zip(v, b)]
    return v

queue = [(L8.M8[c], PI[c]) for c in 'ABC']  # nonempty words only (empty word: 8 vs 9)
pairs = []
while queue:
    Y8, Y9 = queue.pop()
    r = reduce(flat(Y8, Y9))
    nz = next((i for i, a in enumerate(r) if a != 0), None)
    if nz is None:
        continue
    basis.append((nz, r)); pairs.append((Y8, Y9))
    for c in 'ABC':
        queue.append((Y8.dot(L8.M8[c]), Y9.dot(PI[c])))
bad = [int(sum(Y8[i, i] for i in range(8))) - int(sum(Y9[i, i] for i in range(9))) for Y8, Y9 in pairs]
print('reachable span dimension', len(basis), '; max |tr8 - tr9| on spanning set', max(map(abs, bad)))
print('EQUIVALENT for all words' if all(b == 0 for b in bad) else 'NOT EQUIVALENT')

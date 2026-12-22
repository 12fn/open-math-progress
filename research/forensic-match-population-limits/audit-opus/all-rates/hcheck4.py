"""Symbolic haplotype F at L=4 against ratio.py."""
import sys, pickle
from fractions import Fraction as Q
tables = sys.argv[1]; sys.argv = ['x', tables]
from gsym import value
import ratio
def at(P, q, c):
    qs, cs = [Q(1)], [Q(1)]
    for _ in range(260): qs.append(qs[-1]*q); cs.append(cs[-1]*c)
    return sum(int(a)*qs[int(i)]*cs[int(j)] for (i, j), a in P.to_dict().items())
T = pickle.load(open(tables, 'rb')); L = 4; k = 0
P = {m: value({g: (len(g), o) for g, o in T[m].items() if len(g) <= L}, {((0, 1),)*L: 1}, verbose=False) for m in 'UM'}
F = P['M']/P['U']; print('terms', len(F.n), len(F.d), flush=True)
for N in (1, 2, 3, 7, 40):
    for u in (Q(1, 50), Q(1, 3), Q(9, 10)):
        m = {s: ratio.moments(s, N, u, L)[ratio.E_(L)] for s in 'UM'}; r, c = (1-u)**2, Q(1, 2*N)
        assert m['M']/m['U'] == at(F.n, r, c)/at(F.d, r, c); k += 1
print('haplotypes L=4: symbolic F = ratio.py at', k, 'points, incl. N=1,2,3')

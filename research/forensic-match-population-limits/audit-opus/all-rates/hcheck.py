"""Symbolic haplotype F (L=2,3) against ratio.py; symbolic genotype F at u->1 against the endpoint formula of the main page."""
import sys, pickle
from fractions import Fraction as Q
tables, genof = sys.argv[1:3]; sys.argv = ['x', tables]
import gsym, gpos
from gsym import value
import ratio
def at(P, q, c): return sum(int(a)*q**int(i)*c**int(j) for (i, j), a in P.to_dict().items())
T = pickle.load(open(tables, 'rb')); k = 0
for L in (2, 3):
    P = {m: value({g: (len(g), o) for g, o in T[m].items() if len(g) <= L}, {((0, 1),)*L: 1}, verbose=False) for m in 'UM'}
    F = P['M']/P['U']
    for N in (1, 2, 3, 5, 40, 10**4):
        for u in (Q(1, 1000), Q(1, 3), Q(9, 10)):
            m = {s: ratio.moments(s, N, u, L)[ratio.E_(L)] for s in 'UM'}
            r, c = (1-u)**2, Q(1, 2*N)
            assert m['M']/m['U'] == at(F.n, r, c)/at(F.d, r, c); k += 1
print('haplotypes: symbolic F = ratio.py at', k, 'points, L=2,3, incl. N=1,2')
d = pickle.load(open(genof, 'rb')); n, e = map(gpos.fast, d['F'])
lo = min(int(i) for i, j in e.to_dict()); assert lo == min(int(i) for i, j in n.to_dict())
nn = {int(j): int(a) for (i, j), a in n.to_dict().items() if i == lo}; ee = {int(j): int(a) for (i, j), a in e.to_dict().items() if i == lo}
ev = lambda p, c: sum(a*c**j for j, a in p.items())
deg = max(list(nn)+list(ee))+6
for D in range(4, 4+2*deg, 1):                      # more points than the degree of the cross product
    c = Q(1, D); assert ev(nn, c)*(2*D**4+11*D**3+28*D**2-30*D+5) == ev(ee, c)*2*D**3*(4*D+1)
print('genotypes: lowest-order part in q equals the base endpoint formula identically in N (', 2*deg, 'points, degree <=', deg, ')')

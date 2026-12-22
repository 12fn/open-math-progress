"""Haplotype L=2,3 (symbolic in r and N): bound and monotonicity in N."""
import sys, pickle
import gsym, gpos
from gsym import R, value, ctx
T = pickle.load(open(sys.argv[1], 'rb'))
for L in map(int, sys.argv[2:]):
    P = {}
    for m in 'UM':
        t = {g: (len(g), o) for g, o in T[m].items() if len(g) <= L}
        P[m] = value(t, {((0, 1),)*L: 1}, verbose=False)       # variable q here means r=(1-u)^2
    F = P['M']/P['U']; print('L', L, 'F degrees (r,c)', F.n.degrees(), F.d.degrees(), len(F.n), len(F.d), flush=True)
    for D0 in (2, 4): gpos.prove(F.n, F.d, 2**(L-1), D0)

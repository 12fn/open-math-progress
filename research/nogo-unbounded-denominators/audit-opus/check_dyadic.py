import sys, time
sys.path.insert(0, '..')
from generate import dyadic, panel, chain
from decomp import decomposed_value, reach_check, Board
from nogo import value
import cgt
from fractions import Fraction as F
which = sys.argv[1]
if which == 'panels':
    for n in range(1, int(sys.argv[2]) + 1):
        rows = chain(n) if n % 2 else chain(n)  # padding parity irrelevant to value
        b = Board(rows); assert b.legal_position({})
        g, s = value(b)
        print('panel', n, 'states', s, 'value', cgt.show(g), 'claim', F(1, 2) - F(1, 2 ** (n + 1)), flush=True)
elif which == 'whole':
    p, e = int(sys.argv[2]), int(sys.argv[3])
    rows = dyadic(p, e); b = Board(rows)
    g, s = value(b)
    print('whole', p, e, len(rows), 'x', len(rows[0]), 'vac', len(b.vac), 'states', s, 'value', cgt.show(g), flush=True)
else:
    for pe in sys.argv[2:]:
        p, e = map(int, pe.split('/'))
        t = time.time(); rows = dyadic(p, e)
        assert len(rows) == len(rows[0])
        nst = reach_check(rows)
        g, frozen, parts = decomposed_value(rows)
        print(f'{p}/2^{e}: {len(rows)}x{len(rows)}, {nst} stones each, frozen {len(frozen)}, regions {parts}, value {cgt.show(g)}, claim {F(p, 2**e)}, ok={cgt.show(g)==str(F(p,2**e))} [{time.time()-t:.0f}s]', flush=True)

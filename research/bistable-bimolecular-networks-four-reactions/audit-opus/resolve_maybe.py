#!/usr/bin/env python3
"""Re-examine 'maybe' cases from search.py output: reclassify with tighter
relative tolerances (search2), then for remaining uncertain origins simulate
the ODE from small initial conditions to see whether the origin attracts.
Usage: resolve_maybe.py run_*.jsonl
"""
import sys, json
import numpy as np
from scipy.integrate import solve_ivp
import search2 as S

class FixedRng:
    def __init__(self, k): self.k = np.log10(np.array(k))[None, :]
    def uniform(self, lo, hi, size): return self.k

def rhs(net, k):
    Sx, V = S.field_terms(net)
    def f(t, z):
        z = np.maximum(z, 0)
        m = k * np.prod(z[None, :] ** Sx, axis=1)
        return m @ V
    return f

def origin_attracts(net, k):
    f = rhs(net, np.array(k))
    r0 = 1e-3
    for ang in (0.1, 0.785, 1.47):
        z0 = r0 * np.array([np.cos(ang), np.sin(ang)])
        s = solve_ivp(f, (0, 1e4), z0, method='LSODA', rtol=1e-8, atol=1e-18)
        if not np.linalg.norm(s.y[:, -1]) < r0:
            return False
    for ang in np.linspace(0.05, np.pi / 2 - 0.05, 7):
        z0 = r0 * np.array([np.cos(ang), np.sin(ang)])
        s = solve_ivp(f, (0, 1e8), z0, method='LSODA', rtol=1e-9, atol=1e-18, t_eval=[1e5, 1e8])
        if s.y.shape[1] < 2: return False
        n1, n2 = np.linalg.norm(s.y[:, 0]), np.linalg.norm(s.y[:, 1])
        # must still be shrinking (not parked on a nearby equilibrium) and stay small
        if not (n1 < 0.5 * r0 and n2 < 0.1 * n1):
            return False
    return True

out = {'nets': 0, 'samples': 0, 'resolved_no': 0, 'bistable_confirmed': [], 'still_uncertain': []}
for path in sys.argv[1:]:
    for line in open(path):
        r = json.loads(line)
        if not r['maybe']:
            continue
        out['nets'] += 1
        net = tuple(r['net'][i:i + 2] for i in range(0, 8, 2))
        for k in r['maybe_rates']:
            out['samples'] += 1
            res = S.analyze(net, 1, FixedRng(k))
            if res['hits']:
                out['bistable_confirmed'].append((r['net'], res['hit_kinds'], k)); continue
            if not res['maybe']:
                out['resolved_no'] += 1; continue
            kinds = res['maybe_kinds'][0].split('+')
            certain = [x for x in kinds if not x.endswith('?')]
            unc = [x for x in kinds if x.endswith('?')]
            if unc == ['O?'] and len(certain) >= 1:
                if origin_attracts(net, k):
                    out['bistable_confirmed'].append((r['net'], kinds + ['O-sim-attracts'], k))
                else:
                    out['resolved_no'] += 1
            else:
                out['still_uncertain'].append((r['net'], kinds, k))
print(json.dumps({k: (v if not isinstance(v, list) else len(v)) for k, v in out.items()}))
print('CONFIRMED nets:', sorted({x[0] for x in out['bistable_confirmed']}))
for x in out['still_uncertain'][:40]:
    print('UNC', x)
